use miette::Diagnostic;
use thiserror::Error;

use super::EquivalenceContext;
use crate::expressions::ExpressionKind;
use crate::package::Export;
use crate::packageinstance::PackageInstance;
use crate::packageinstance::{
    full_inst_type_mapping, game_inst_type_mapping_vec, pkg_inst_type_mapping_vec,
};
use crate::theorem::GameInstance;
use crate::transforms::samplify::SampleInfo;
use crate::types::TypeKind;
use crate::util::smtparser::SmtParser;
use crate::writers::smt::contexts::GameInstanceContext;
use crate::writers::smt::exprs::SmtExpr;
use crate::writers::smt::exprs::SmtLet;
use crate::writers::smt::patterns;
use crate::writers::smt::patterns::datastructures::DatastructurePattern;
use crate::writers::smt::patterns::functions::FunctionPattern;

use crate::gamehops::equivalence::error::{Error, Result};
use itertools::Itertools;

#[derive(Error, Diagnostic, Debug)]
#[error("custom smt in invariant file:\n{expr}")]
#[diagnostic(code(domino::theorem::custom_smt), severity(Warning))]
pub struct CustomSmtWarning {
    pub expr: SmtExpr,
}

#[derive(Debug, Clone)]
pub enum SmtStatementKind {
    StateRelation {
        name: String,
    },
    GeneralRelation {
        name: String,
        oracle: String,
    },
    PackageInvariant {
        name: String,
        package: String,
        game: String,
    },
    GameInvariant {
        name: String,
        game: String,
    },
    SubGameInvariant {
        name: String,
        game: String,
        packages: Vec<String>,
    },
    GameGeneralRelation {
        name: String,
        game: String,
        oracle: String,
    },
    Function {
        name: String,
    },
    Other,
}

impl SmtStatementKind {
    pub fn name(&self) -> String {
        match self {
            SmtStatementKind::StateRelation { name } | SmtStatementKind::Function { name } => {
                name.clone()
            }
            SmtStatementKind::GeneralRelation { name, oracle } => {
                format!("general-relation!{name}!{oracle}!")
            }
            SmtStatementKind::GameGeneralRelation { name, game, oracle } => {
                format!("game-general-relation!{name}!{oracle}!{game}!")
            }
            SmtStatementKind::GameInvariant { name, game } => {
                format!("game-invariant!{name}!{game}!")
            }
            SmtStatementKind::SubGameInvariant {
                name,
                game,
                packages,
            } => {
                let packages = packages.iter().join("-");
                format!("subgame-invariant!{name}!{game}!{packages}!")
            }
            SmtStatementKind::PackageInvariant {
                name,
                package,
                game,
            } => format!("package-invariant!{name}!{game}-{package}!"),
            SmtStatementKind::Other => String::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SmtStmt {
    pub kind: SmtStatementKind,
    pub expr: SmtExpr,
}

/* The generic SMT Parser expects to be able to convert Expr:s into
 * Stmt:s. This happens when a top-level smt expression is not one of
 * the statement types (i.e. a macro or a define-fun) -- because the
 * smt parser deals with Stmt:s on its toplevel.
 *
 * At the same time, this is exactly when we want to loudly warn about
 * custom smt code within the user provided smt files.
 *
 * This error message inside the conversion function achieves exactly
 * what we want -- but clearly a cleaner solution would be welcome
 */
impl From<SmtExpr> for SmtStmt {
    fn from(value: SmtExpr) -> Self {
        eprintln!(
            "{:?}",
            miette::Report::new(CustomSmtWarning {
                expr: value.clone()
            })
        );

        SmtStmt {
            kind: SmtStatementKind::Other,
            expr: value,
        }
    }
}

struct SmtRewriteEquivalence<'a> {
    context: &'a EquivalenceContext<'a>,
    content: Vec<SmtStmt>,
}

struct SmtRewriteGame<'a> {
    context: &'a GameInstanceContext<'a>,
    package: Option<&'a PackageInstance>,
    content: Vec<SmtStmt>,
    type_mapping: Vec<(SmtExpr, SmtExpr)>,
}

impl<'a> SmtRewriteEquivalence<'a> {
    fn new(context: &'a EquivalenceContext) -> Self {
        Self {
            context,
            content: Vec::new(),
        }
    }
}

impl<'a> SmtRewriteGame<'a> {
    fn new_with_game(context: &'a GameInstanceContext) -> Self {
        let game_mapping = game_inst_type_mapping_vec(&context.game_inst().types);
        Self {
            context,
            package: None,
            content: Vec::new(),
            type_mapping: game_mapping
                .into_iter()
                .map(|(ty1, ty2)| (ty1.into(), ty2.into()))
                .collect(),
        }
    }

    fn new_with_package(context: &'a GameInstanceContext, package: &'a PackageInstance) -> Self {
        let game_mapping = game_inst_type_mapping_vec(&context.game_inst().types);
        let package_mapping = pkg_inst_type_mapping_vec(&package.types);
        let full_mapping = full_inst_type_mapping(&package_mapping, &game_mapping)
            .map(|(ty1, ty2)| (ty1.into(), ty2.into()))
            .collect();

        log::warn!("{full_mapping:?}");

        Self {
            context,
            package: Some(package),
            content: Vec::new(),
            type_mapping: full_mapping,
        }
    }

    fn rewrite_type(&self, expr: SmtExpr) -> SmtExpr {
        match expr {
            SmtExpr::Atom(_) => self
                .type_mapping
                .iter()
                .find_map(|(orig, repl)| {
                    if orig == &expr {
                        Some(repl.clone())
                    } else {
                        None
                    }
                })
                .unwrap_or(expr.clone()),
            SmtExpr::List(list) => SmtExpr::List(
                list.into_iter()
                    .map(|expr| self.rewrite_type(expr))
                    .collect(),
            ),
            SmtExpr::Comment(_) => expr,
        }
    }
}

fn rewrite_functions(rules: &[(SmtExpr, SmtExpr)], expr: SmtExpr) -> SmtExpr {
    match expr {
        SmtExpr::Atom(_) => {
            if let Some(replacement) = rules.iter().find_map(|(from, to)| {
                if &expr == from {
                    Some(to.clone())
                } else {
                    None
                }
            }) {
                replacement
            } else {
                expr
            }
        }
        SmtExpr::Comment(_) => expr,
        SmtExpr::List(list) => SmtExpr::List(
            list.into_iter()
                .map(|expr| rewrite_functions(rules, expr))
                .collect(),
        ),
    }
}

fn generate_func_aliases_game<'a>(
    game: &'a GameInstance,
    prefix: String,
) -> impl Iterator<Item = (SmtExpr, SmtExpr)> + use<'a> {
    game.game
        .pkgs
        .iter()
        .flat_map({
            let prefix = prefix.clone();
            move |pkg| generate_func_aliases_package(pkg, format!("{prefix}.{}", pkg.name))
        })
        .chain(game.consts.iter().filter_map(move |(ident, expr)| {
            if matches!(ident.ty.kind(), TypeKind::Fn(_, _)) {
                if let ExpressionKind::Identifier(thm_ident) = expr.kind() {
                    let func_name = thm_ident.as_theorem_identifier().unwrap().ident_ref();
                    Some((
                        format!("{}.{}", prefix, ident.name).into(),
                        format!("<<func-{func_name}>>").into(),
                    ))
                } else {
                    unreachable!("The only expressions producing a function are identifiers");
                }
            } else {
                None
            }
        }))
}

fn generate_func_aliases_package<'a>(
    pkg: &'a PackageInstance,
    prefix: String,
) -> impl Iterator<Item = (SmtExpr, SmtExpr)> + use<'a> {
    pkg.params.iter().filter_map(move |(ident, expr)| {
        if matches!(ident.ty.kind(), TypeKind::Fn(_, _)) {
            if let ExpressionKind::Identifier(thm_ident) = expr.kind() {
                let func_name = thm_ident.as_theorem_identifier().unwrap().ident_ref();
                Some((
                    format!("{}.{}", prefix, ident.name).into(),
                    format!("<<func-{func_name}>>").into(),
                ))
            } else {
                unreachable!("The only expressions producing a function are identifiers");
            }
        } else {
            None
        }
    })
}

fn gen_returnbinding(
    game: &GameInstance,
    return_value: &str,
    export: &Export,
) -> Vec<(String, SmtExpr)> {
    let pkginst = &game.game().pkgs[export.to()];
    let pattern = patterns::ReturnPattern {
        game_name: &game.game().name,
        game_params: &game.consts,
        pkg_name: &pkginst.pkg.name,
        pkg_params: &pkginst.params,
        pkg_types: &pkginst.types,
        oracle_name: &export.sig().name,
    };
    let spec = pattern.datastructure_spec(&export.sig().ty);
    let (_, selectors) = &spec.0[0];

    selectors
        .iter()
        .map(|sel| match sel {
            patterns::ReturnSelector::GameState => (
                format!("{return_value}.state"),
                (pattern.selector_name(sel), return_value).into(),
            ),
            patterns::ReturnSelector::ReturnValueOrAbort { .. } => (
                format!("{return_value}.value"),
                (pattern.selector_name(sel), return_value).into(),
            ),
        })
        .collect()
}

fn gen_pkgbinding(
    game: &GameInstance,
    game_state: &str,
    limit: Option<&[String]>,
) -> Vec<(String, SmtExpr)> {
    let state_pattern = patterns::GameStatePattern {
        game_name: game.game_name(),
        params: &game.consts,
    };
    let state_info = patterns::GameStateDeclareInfo {
        game_inst: game,
        sample_info: &SampleInfo::default(),
    };

    let state_spec = state_pattern.datastructure_spec(&state_info);
    let (_, state_selectors) = &state_spec.0[0];

    let const_pattern = patterns::GameConstsPattern {
        game_name: game.game_name(),
        params: &game.consts,
    };
    let const_spec = const_pattern.datastructure_spec(&game.game);

    let (_, const_selectors) = &const_spec.0[0];
    let game_consts = format!("<<game-consts-{}>>", game.name());

    state_selectors
        .iter()
        .filter_map(|sel| match sel {
            patterns::GameStateSelector::Randomness { .. } => None,
            patterns::GameStateSelector::PackageInstance { pkg_inst_name, .. } => {
                if let Some(limit) = limit {
                    if limit.iter().all(|pkg| pkg != pkg_inst_name) {
                        return None;
                    }
                }
                Some((
                    format!("{game_state}.{pkg_inst_name}"),
                    (state_pattern.selector_name(sel), game_state).into(),
                ))
            }
        })
        .chain(const_selectors.iter().map(|sel| {
            let varname = sel.name;
            (
                format!("{game_state}.{varname}"),
                (const_pattern.selector_name(sel), game_consts.clone()).into(),
            )
        }))
        .collect()
}

fn gen_varbinding(
    package: &PackageInstance,
    game: &GameInstance,
    package_state: &str,
) -> Vec<(String, SmtExpr)> {
    let state_pattern = patterns::PackageStatePattern {
        pkg_name: package.pkg_name(),
        params: &package.params,
        types: &package.types,
    };

    let state_spec = state_pattern.datastructure_spec(&package.pkg);
    let (_, state_selectors) = &state_spec.0[0];

    let const_pattern = patterns::PackageConstsPattern {
        pkg_name: package.pkg_name(),
        params: &package.params,
    };
    let const_spec = const_pattern.datastructure_spec(&package.pkg);

    let (_, const_selectors) = &const_spec.0[0];

    let pkg_consts = patterns::const_mapping::PackageConstMappingFunction {
        game_name: game.game_name(),
        game_params: &game.consts,
        pkg_name: package.pkg_name(),
        pkg_inst_name: package.name(),
        params: &package.params,
    }
    .call(&[format!("<<game-consts-{}>>", game.name()).into()])
    .unwrap();

    state_selectors
        .iter()
        .map(|sel| {
            let varname = sel.name;
            (
                format!("{package_state}.{varname}"),
                (state_pattern.selector_name(sel), package_state).into(),
            )
        })
        .chain(const_selectors.iter().map(|sel| {
            let varname = sel.name;
            (
                format!("{package_state}.{varname}"),
                (const_pattern.selector_name(sel), pkg_consts.clone()).into(),
            )
        }))
        .collect()
}

impl SmtRewriteEquivalence<'_> {
    fn equivalence_name(&self) -> String {
        format!(
            "{} = {}",
            self.context.equivalence().left_name,
            self.context.equivalence().right_name
        )
    }
}

impl SmtRewriteGame<'_> {
    fn handle_define_game_invariant_helper(
        &mut self,
        invname: &str,
        body: SmtExpr,
        packages: Option<&[String]>,
    ) -> Result<SmtExpr> {
        let func_aliases: Vec<_> =
            generate_func_aliases_game(self.context.game_inst(), "game".to_string()).collect();

        let gamestate_pattern = self.context.datastructure_game_state_pattern();
        let gamestate_sort = gamestate_pattern.sort_name();

        let pkgbindings = gen_pkgbinding(self.context.game_inst(), "game", packages);
        let varbindings: Vec<_> = self
            .context
            .game()
            .pkgs
            .iter()
            .filter(|pkg_inst| {
                if let Some(packages) = packages {
                    if packages.iter().all(|pkg| pkg != pkg_inst.name()) {
                        return false;
                    }
                }
                true
            })
            .flat_map(|pkg| {
                gen_varbinding(pkg, self.context.game_inst(), &format!("game.{}", pkg.name))
            })
            .collect();

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages: SmtExpr = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        }
        .into();

        Ok((
            "define-fun",
            invname,
            vec![(
                SmtExpr::Atom("game".to_string()),
                SmtExpr::Atom(gamestate_sort),
            )
                .into()],
            "Bool",
            bindpackages,
        )
            .into())
    }
}

impl SmtParser<Error> for SmtRewriteGame<'_> {
    type Expr = SmtExpr;
    type Stmt = SmtStmt;

    fn handle_atom(&mut self, content: &str) -> Result<SmtExpr> {
        Ok(SmtExpr::Atom(content.to_string()))
    }

    fn handle_list(&mut self, content: Vec<SmtExpr>) -> Result<SmtExpr> {
        if content.len() > 2 && (content[0] == "forall".into() || content[0] == "exist".into()) {
            if let SmtExpr::List(quantified) = &content[1] {
                let quantified = quantified
                    .iter()
                    .map(|smtexpr| {
                        if let SmtExpr::List(binding) = &smtexpr {
                            if let [name, ty] = &binding[..] {
                                return SmtExpr::List(vec![
                                    name.clone(),
                                    self.rewrite_type(ty.clone()),
                                ]);
                            }
                        }
                        smtexpr.clone()
                    })
                    .collect();
                let mut new_content = vec![content[0].clone(), SmtExpr::List(quantified)];
                new_content.extend(content[2..].iter().cloned());
                return Ok(SmtExpr::List(new_content));
            }
        }
        Ok(SmtExpr::List(content))
    }

    fn handle_sexp(&mut self, parsed: SmtStmt) -> Result<()> {
        self.content.push(parsed);
        Ok(())
    }

    fn handle_definefun(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        ty: &str,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let expr = ("define-fun", funname, args, ty, body).into();

        Ok(SmtStmt {
            kind: SmtStatementKind::Function {
                name: funname.to_string(),
            },
            expr,
        })
    }

    fn handle_define_game_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        let kind = SmtStatementKind::GameInvariant {
            name: invname.to_string(),
            game: self.context.game_inst_name().to_string(),
        };

        let expr = self.handle_define_game_invariant_helper(&kind.name(), body, None)?;
        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_subgame_invariant(
        &mut self,
        invname: &str,
        packages: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let packages: Vec<_> = packages.iter().map(ToString::to_string).collect();
        let kind = SmtStatementKind::SubGameInvariant {
            name: invname.to_string(),
            game: self.context.game_inst_name().to_string(),
            packages: packages.clone(),
        };

        let expr = self.handle_define_game_invariant_helper(&kind.name(), body, Some(&packages))?;
        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_package_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        let Some(package) = self.package else {
            return Err(Error::RewriteNeedsPackageContext {
                defn: format!("(define-package-invariant {invname} {body})"),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_package(package, "pkg".to_string()).collect();

        let gamestate_pattern = self.context.datastructure_game_state_pattern();
        let gamestate_sort = gamestate_pattern.sort_name();

        let varbindings = gen_varbinding(package, self.context.game_inst(), "pkg");
        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };
        let bindpkg: SmtExpr = SmtLet {
            bindings: vec![(
                "pkg".to_string(),
                self.context
                    .smt_access_gamestate_pkgstate("game", package.name())
                    .unwrap(),
            )],
            body: bindvars,
        }
        .into();

        let kind = SmtStatementKind::PackageInvariant {
            name: invname.to_string(),
            package: self.package.unwrap().name().to_string(),
            game: self.context.game_inst_name().to_string(),
        };

        let expr = (
            "define-fun",
            &kind.name(),
            vec![(
                SmtExpr::Atom("game".to_string()),
                SmtExpr::Atom(gamestate_sort),
            )
                .into()],
            "Bool",
            bindpkg,
        )
            .into();

        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_game_lemma(
        &mut self,
        lemma_name: &str,
        oracle_name: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let gamestate_pattern = self.context.datastructure_game_state_pattern();

        let Some(oracle_export) = self
            .context
            .game()
            .exports
            .iter()
            .find(|export| export.name() == oracle_name)
        else {
            return Err(Error::UnknownLemmaName {
                lemma_name: lemma_name.to_string(),
                oracle_name: oracle_name.to_string(),
            });
        };
        let oracle_return_pattern = patterns::ReturnPattern {
            game_name: self.context.game_name(),
            game_params: self.context.game_params(),
            pkg_name: &self.context.game().pkgs[oracle_export.to()].pkg.name,
            pkg_params: &self.context.game().pkgs[oracle_export.to()].params,
            pkg_types: &self.context.game().pkgs[oracle_export.to()].types,
            oracle_name: &oracle_export.sig().name,
        };

        let [old, ret, ..] = &args[..] else {
            return Err(Error::IncorrectNumberOfArguments {
                argument: format!(
                    "({})",
                    args.iter().map(|sexpr| format!("{sexpr}")).join(" ")
                ),
                expected: "at least 2".to_string(),
                equivalence: self.context.game_inst_name().to_string(),
            });
        };
        let SmtExpr::Atom(old_name) = old else {
            return Err(Error::IncorrectArgument {
                argument: format!("{old}"),
                equivalence: self.context.game_inst_name().to_string(),
            });
        };
        let SmtExpr::Atom(return_name) = ret else {
            return Err(Error::IncorrectArgument {
                argument: format!("{ret}",),
                equivalence: self.context.game_inst_name().to_string(),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_game(self.context.game_inst(), old_name.to_string()).collect();

        let retbindings = gen_returnbinding(self.context.game_inst(), return_name, oracle_export);

        let mut pkgbindings = gen_pkgbinding(self.context.game_inst(), old_name, None);
        pkgbindings.extend(gen_pkgbinding(
            self.context.game_inst(),
            &format!("{return_name}.state"),
            None,
        ));

        let mut varbindings: Vec<_> = self
            .context
            .game()
            .pkgs
            .iter()
            .flat_map(|pkg| {
                gen_varbinding(
                    pkg,
                    self.context.game_inst(),
                    &format!("{old_name}.{}", pkg.name),
                )
            })
            .collect();
        varbindings.extend(self.context.game().pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                self.context.game_inst(),
                &format!("{return_name}.state.{}", pkg.name),
            )
        }));

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        };
        let bindreturn: SmtExpr = SmtLet {
            bindings: retbindings,
            body: bindpackages,
        }
        .into();
        let mut newargs: Vec<SmtExpr> = vec![
            (old_name.clone(), gamestate_pattern.sort_name()).into(),
            (return_name.clone(), oracle_return_pattern.sort_name()).into(),
        ];
        newargs.extend(args.into_iter().skip(2).map(|arg| {
            if let SmtExpr::List(l) = arg {
                SmtExpr::List(vec![l[0].clone(), self.rewrite_type(l[1].clone())])
            } else {
                arg
            }
        }));

        let kind = SmtStatementKind::GameGeneralRelation {
            name: lemma_name.to_string(),
            game: self.context.game_inst_name().to_string(),
            oracle: oracle_name.to_string(),
        };

        let expr = ("define-fun", kind.name(), newargs, "Bool", bindreturn).into();

        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_state_relation(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        Err(Error::RewriteNeedsPackageContext {
            defn: format!(
                "(define-state-relation {funname} ({}) {body})",
                args.into_iter().join(" ")
            ),
        })
    }
    fn handle_define_lemma(
        &mut self,
        lemma_name: &str,
        oracle_name: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        Err(Error::RewriteNeedsPackageContext {
            defn: format!(
                "(define-lemma {lemma_name} {oracle_name} ({}) {body})",
                args.into_iter().join(" ")
            ),
        })
    }
}

impl SmtParser<Error> for SmtRewriteEquivalence<'_> {
    type Expr = SmtExpr;
    type Stmt = SmtStmt;

    fn handle_atom(&mut self, content: &str) -> Result<SmtExpr> {
        Ok(SmtExpr::Atom(content.to_string()))
    }

    fn handle_list(&mut self, content: Vec<SmtExpr>) -> Result<SmtExpr> {
        Ok(SmtExpr::List(content))
    }

    fn handle_sexp(&mut self, parsed: SmtStmt) -> Result<()> {
        self.content.push(parsed);
        Ok(())
    }

    fn handle_definefun(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        ty: &str,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let expr = ("define-fun", funname, args, ty, body).into();

        Ok(SmtStmt {
            kind: SmtStatementKind::Function {
                name: funname.to_string(),
            },
            expr,
        })
    }

    fn handle_define_state_relation(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let left_game_inst = self
            .context
            .theorem()
            .find_game_instance(&self.context.equivalence().left_name)
            .unwrap();
        let right_game_inst = self
            .context
            .theorem()
            .find_game_instance(&self.context.equivalence().right_name)
            .unwrap();
        let left_game_state_pattern = patterns::GameStatePattern {
            game_name: left_game_inst.game_name(),
            params: &left_game_inst.consts,
        };
        let right_game_state_pattern = patterns::GameStatePattern {
            game_name: right_game_inst.game_name(),
            params: &right_game_inst.consts,
        };

        let [left_arg, right_arg] = &args[..] else {
            return Err(Error::IncorrectNumberOfArguments {
                argument: format!(
                    "({})",
                    args.iter().map(|sexpr| format!("{sexpr}")).join(" ")
                ),
                expected: "2".to_string(),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_arg_name) = left_arg else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_arg}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_arg_name) = right_arg else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_arg}",),
                equivalence: self.equivalence_name(),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_game(left_game_inst, left_arg_name.to_string())
                .chain(generate_func_aliases_game(
                    right_game_inst,
                    right_arg_name.to_string(),
                ))
                .collect();

        let mut pkgbindings = Vec::new();
        pkgbindings.extend(gen_pkgbinding(left_game_inst, left_arg_name, None));
        pkgbindings.extend(gen_pkgbinding(right_game_inst, right_arg_name, None));

        let mut varbindings = Vec::new();
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_arg_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_arg_name}.{}", pkg.name),
            )
        }));

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages: SmtExpr = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        }
        .into();
        let expr = (
            "define-fun",
            funname,
            vec![
                (left_arg_name.clone(), left_game_state_pattern.sort_name()).into(),
                (right_arg_name.clone(), right_game_state_pattern.sort_name()).into(),
            ],
            "Bool",
            bindpackages,
        )
            .into();

        Ok(SmtStmt {
            kind: SmtStatementKind::StateRelation {
                name: funname.to_string(),
            },
            expr,
        })
    }

    fn handle_define_lemma(
        &mut self,
        lemma_name: &str,
        oracle_name: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let left_game_inst = self
            .context
            .theorem()
            .find_game_instance(&self.context.equivalence().left_name)
            .unwrap();
        let right_game_inst = self
            .context
            .theorem()
            .find_game_instance(&self.context.equivalence().right_name)
            .unwrap();
        let left_game_state_pattern = patterns::GameStatePattern {
            game_name: left_game_inst.game_name(),
            params: &left_game_inst.consts,
        };
        let right_game_state_pattern = patterns::GameStatePattern {
            game_name: right_game_inst.game_name(),
            params: &right_game_inst.consts,
        };

        let Some(left_oracle_export) = left_game_inst
            .game()
            .exports
            .iter()
            .find(|export| export.name() == oracle_name)
        else {
            return Err(Error::UnknownLemmaName {
                lemma_name: lemma_name.to_string(),
                oracle_name: oracle_name.to_string(),
            });
        };
        let left_oracle_return_pattern = patterns::ReturnPattern {
            game_name: left_game_inst.game_name(),
            game_params: &left_game_inst.consts,
            pkg_name: &left_game_inst.game.pkgs[left_oracle_export.to()].pkg.name,
            pkg_params: &left_game_inst.game.pkgs[left_oracle_export.to()].params,
            pkg_types: &left_game_inst.game.pkgs[left_oracle_export.to()].types,
            oracle_name: &left_oracle_export.sig().name,
        };

        let Some(right_oracle_export) = right_game_inst
            .game()
            .exports
            .iter()
            .find(|export| export.name() == oracle_name)
        else {
            return Err(Error::UnknownLemmaName {
                lemma_name: lemma_name.to_string(),
                oracle_name: oracle_name.to_string(),
            });
        };
        let right_oracle_return_pattern = patterns::ReturnPattern {
            game_name: right_game_inst.game_name(),
            game_params: &right_game_inst.consts,
            pkg_name: &right_game_inst.game.pkgs[right_oracle_export.to()].pkg.name,
            pkg_params: &right_game_inst.game.pkgs[right_oracle_export.to()].params,
            pkg_types: &right_game_inst.game.pkgs[right_oracle_export.to()].types,
            oracle_name: &right_oracle_export.sig().name,
        };

        let [left_old, right_old, left_return, right_return, ..] = &args[..] else {
            return Err(Error::IncorrectNumberOfArguments {
                argument: format!(
                    "({})",
                    args.iter().map(|sexpr| format!("{sexpr}")).join(" ")
                ),
                expected: "at least 4".to_string(),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_old_name) = left_old else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_old}"),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_old_name) = right_old else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_old}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_return_name) = left_return else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_return}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_return_name) = right_return else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_return}",),
                equivalence: self.equivalence_name(),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_game(left_game_inst, left_old_name.to_string())
                .chain(generate_func_aliases_game(
                    right_game_inst,
                    right_old_name.to_string(),
                ))
                .collect();

        let mut retbindings = Vec::new();
        retbindings.extend(gen_returnbinding(
            left_game_inst,
            left_return_name,
            left_oracle_export,
        ));
        retbindings.extend(gen_returnbinding(
            right_game_inst,
            right_return_name,
            right_oracle_export,
        ));

        let mut pkgbindings = Vec::new();
        pkgbindings.extend(gen_pkgbinding(left_game_inst, left_old_name, None));
        pkgbindings.extend(gen_pkgbinding(
            left_game_inst,
            &format!("{left_return_name}.state"),
            None,
        ));
        pkgbindings.extend(gen_pkgbinding(right_game_inst, right_old_name, None));
        pkgbindings.extend(gen_pkgbinding(
            right_game_inst,
            &format!("{right_return_name}.state"),
            None,
        ));

        let mut varbindings = Vec::new();
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_old_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_return_name}.state.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_old_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_return_name}.state.{}", pkg.name),
            )
        }));

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        };
        let bindreturn: SmtExpr = SmtLet {
            bindings: retbindings,
            body: bindpackages,
        }
        .into();
        let mut newargs: Vec<SmtExpr> = vec![
            (left_old_name.clone(), left_game_state_pattern.sort_name()).into(),
            (right_old_name.clone(), right_game_state_pattern.sort_name()).into(),
            (
                left_return_name.clone(),
                left_oracle_return_pattern.sort_name(),
            )
                .into(),
            (
                right_return_name.clone(),
                right_oracle_return_pattern.sort_name(),
            )
                .into(),
        ];
        newargs.extend(args.into_iter().skip(4));

        let kind = SmtStatementKind::GeneralRelation {
            name: lemma_name.to_string(),
            oracle: oracle_name.to_string(),
        };

        let expr = ("define-fun", kind.name(), newargs, "Bool", bindreturn).into();

        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_package_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        Err(Error::RewriteNotGameInstanceContext {
            defn: format!("(define-package-invariant {invname} {body})"),
        })
    }
    fn handle_define_game_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        Err(Error::RewriteNotGameInstanceContext {
            defn: format!("(define-game-invariant {invname} {body})"),
        })
    }
    fn handle_define_subgame_invariant(
        &mut self,
        invname: &str,
        packages: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let packages = packages.into_iter().join(", ");
        Err(Error::RewriteNotGameInstanceContext {
            defn: format!("(define-subgame-invariant {invname} packages ({packages}) {body})"),
        })
    }
    fn handle_define_game_lemma(
        &mut self,
        invname: &str,
        oracle: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        Err(Error::RewriteNotGameInstanceContext {
            defn: format!(
                "(define-game-lemma {invname} {oracle} ({}) {body})",
                args.into_iter().join(" ")
            ),
        })
    }
}

pub fn rewrite(context: &EquivalenceContext, content: &str) -> Result<Vec<SmtStmt>> {
    let mut rewriter = SmtRewriteEquivalence::new(context);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}

pub fn rewrite_game(context: &GameInstanceContext, content: &str) -> Result<Vec<SmtStmt>> {
    let mut rewriter = SmtRewriteGame::new_with_game(context);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}

pub fn rewrite_package(
    context: &GameInstanceContext,
    package: &PackageInstance,
    content: &str,
) -> Result<Vec<SmtStmt>> {
    let mut rewriter = SmtRewriteGame::new_with_package(context, package);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}
