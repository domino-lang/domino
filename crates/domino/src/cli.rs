// SPDX-License-Identifier: MIT OR Apache-2.0

use clap::Subcommand;
use wildcard::Wildcard;

use sspverif::{project::configuration::*, util::smtsolver::process::SolverVariant};

#[derive(Subcommand, Debug)]
pub(crate) enum Commands<'a> {
    /// Export to LaTeX
    Latex(Latex),

    /// Prove the whole project.
    Prove(Prove<'a>),

    /// Reformat file or directory
    Format(Format),

    Gamehops(Gamehops),
}

#[derive(clap::Args, Debug)]
#[clap(author, version, about, long_about = None)]
pub(crate) struct Format {
    /// Input to reformat
    pub(crate) input: Option<std::path::PathBuf>,
}

#[derive(clap::Args, Debug)]
#[clap(author, version, about, long_about = None)]
pub(crate) struct Latex {
    /// Solver for graph layouting
    /// TODO: given we have a default here, it seems impossible to choose none
    #[clap(short, long, default_value = "z3")]
    pub(crate) smtsolver: Option<SolverVariant>,
    /// Path to the Domino project. Defaults to searching the current
    /// directory and its ancestors for an `ssp.toml`.
    #[clap(long)]
    pub(crate) path: Option<std::path::PathBuf>,
}

#[derive(clap::Args, Debug, Clone)]
#[clap(author, version, about, long_about = None)]
pub(crate) struct Prove<'a> {
    /// Path to the Domino project. Defaults to searching the current
    /// directory and its ancestors for an `ssp.toml`.
    #[clap(long)]
    pub(crate) path: Option<std::path::PathBuf>,
    #[clap(short, long, default_value = "cvc5")]
    pub(crate) smtsolver: SolverVariant,
    #[clap(short, long)]
    pub(crate) transcript: bool,
    // only check randomness mapping is injective
    #[clap(long)]
    pub(crate) injective_randmap: bool,
    #[clap(long)]
    pub(crate) invariant_start: bool,
    #[clap(long)]
    pub(crate) gamehop: Option<usize>,
    #[clap(long)]
    pub(crate) theorem: Option<String>,
    #[clap(long)]
    pub(crate) game: Vec<String>,
    #[clap(long)]
    pub(crate) oracle: Vec<String>,
    #[clap(long)]
    pub(crate) claim: Vec<String>,
    #[clap(long, default_value_t = 1)]
    pub(crate) parallel: usize,

    #[clap(skip)]
    pub(crate) compiled_claim: Vec<Wildcard<'a>>,
}

#[derive(clap::Args, Debug)]
#[clap(author, version, about, long_about = None)]
pub(crate) struct Gamehops {
    /// Path to the Domino project. Defaults to searching the current
    /// directory and its ancestors for an `ssp.toml`.
    #[clap(long)]
    pub(crate) path: Option<std::path::PathBuf>,
}

impl<'a> ProveConfiguration for Prove<'a> {
    type SolverBackend = sspverif::util::smtsolver::process::ProcessSmtSolverBackend;

    fn solver_backend(&self) -> Self::SolverBackend {
        sspverif::util::smtsolver::process::ProcessSmtSolverBackend::new(self.smtsolver)
    }

    fn transcript(&self) -> bool {
        self.transcript
    }

    fn parallel(&self) -> usize {
        self.parallel
    }

    fn theorem_requested(&self, theorem: &str) -> bool {
        self.theorem
            .as_ref()
            .map(|name| theorem == name)
            .unwrap_or(true)
    }

    fn game_requested(&self, game: &str) -> bool {
        if self.game.is_empty() {
            return true;
        };
        self.game.iter().any(|name| game == name)
    }

    fn gamehop_requested(&self, gamehop: usize) -> bool {
        self.gamehop
            .as_ref()
            .map(|hop| *hop == gamehop)
            .unwrap_or(true)
    }

    fn claim_requested(&self, claim: &str) -> bool {
        if self.compiled_claim.is_empty() {
            return true;
        }

        self.compiled_claim
            .iter()
            .any(|req_claim| req_claim.is_match(claim.as_bytes()))
    }

    fn oracle_requested(&self, export: &str) -> bool {
        if self.oracle.is_empty() {
            return true;
        };
        self.oracle.iter().any(|name| export == name)
    }

    fn restricted_requests(&self) -> bool {
        self.injective_randmap
            || self.invariant_start
            || !self.claim.is_empty()
            || !self.oracle.is_empty()
    }

    fn invariant_start_requested(&self) -> bool {
        self.invariant_start
    }
    fn injectivity_requested(&self) -> bool {
        self.injective_randmap
    }
}

impl Prove<'_> {
    pub(crate) fn init(&mut self) {
        self.compiled_claim = self
            .claim
            .iter()
            .map(|req| Wildcard::from_owned(req.as_bytes().to_vec()).unwrap())
            .collect()
    }
}
