// SPDX-License-Identifier: MIT OR Apache-2.0

use std::sync::{Arc, Mutex};

use indicatif::{MultiProgress, ProgressBar, ProgressIterator};
use indicatif_log_bridge::LogWrapper;

use sspverif::{project::configuration::ProveConfiguration, ui::*};

use sspverif::{
    gamehops::{
        equivalence::{error::Result, ResolvedClaim},
        GameHop,
    },
    package::Export,
    theorem::{GameInstance, Theorem},
};

mod proposition;
use proposition::PropositionBox;

#[derive(Clone)]
pub struct IndicatifUI {
    multi_progress: MultiProgress,
    known_progress: Arc<Mutex<Vec<ProgressBar>>>,
}

impl IndicatifUI {
    pub fn new() -> Self {
        let multi_progress = MultiProgress::new();
        let logger = env_logger::Builder::from_default_env().build();
        LogWrapper::new(multi_progress.clone(), logger)
            .try_init()
            .unwrap();
        Self {
            multi_progress,
            known_progress: Arc::default(),
        }
    }

    fn insert_before(&self, before: &ProgressBar, progress: ProgressBar) -> ProgressBar {
        let progress = self.multi_progress.insert_before(before, progress);

        // we need to keep references to all progress bars as else a
        // println() will remove finished progress bars
        self.known_progress.lock().unwrap().push(progress.clone());
        progress
    }
}

impl Default for IndicatifUI {
    fn default() -> Self {
        Self::new()
    }
}

impl IndicatifUI {
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.multi_progress.println(line)
    }

    pub(crate) fn gamehop_ui(&self) -> IndicatifGamehopUI {
        IndicatifGamehopUI {
            main_ui: self.clone(),
        }
    }

    pub(crate) fn prove_ui<'a, ProveConfig: ProveConfiguration + Sync + Clone>(
        &self,
        config: &'a ProveConfig,
    ) -> IndicatifProveUI<'a, ProveConfig> {
        let progress = self.multi_progress.add(ProgressBar::new(0));

        progress.set_style(indicatif_style::theorem_bar());
        progress.set_message("Project");

        IndicatifProveUI {
            main_ui: self.clone(),
            config,
            progress,
            reports: Arc::default(),
        }
    }

    pub(crate) fn latex_ui(&self) -> IndicatifLatexUI {
        IndicatifLatexUI {
            main_ui: self.clone(),
        }
    }
}

#[derive(Clone)]
pub struct IndicatifProveUI<'a, ProveConfig: ProveConfiguration> {
    main_ui: IndicatifUI,
    config: &'a ProveConfig,
    progress: ProgressBar,
    reports: Arc<Mutex<Vec<String>>>,
}

impl<'a, ProveConfig> IndicatifProveUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn insert_before(&self, before: &ProgressBar, progress: ProgressBar) -> ProgressBar {
        self.main_ui.insert_before(before, progress)
    }

    fn tick(&self) {
        self.progress.tick();
    }

    fn add_report(&self, report: String) {
        self.reports.lock().unwrap().push(report)
    }
}

impl<'a, ProveConfig> ProveUI for IndicatifProveUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveTheoremUI = IndicatifProveTheoremUI<'a, ProveConfig>;
    type ProveGamesUI = IndicatifProveTheoremUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.main_ui.println(line)
    }

    fn start(&self) {}
    fn finish(&self) {
        self.progress.finish();

        if self.config.restricted_requests() {
            println!(
                "\n\n# Success. Verified selected claims (following requested restrictions).\n"
            );
        } else {
            let reports = self.reports.lock().unwrap();

            if reports.is_empty() {
                println!("\n\n# Success. Verified all Gamehops, Game and Package Invariants (no propositions specified).\n");
            } else {
                println!("\n\n# Success. The following Propositions verify:\n");
                for report in reports.iter() {
                    println!("{}", report)
                }
            }
        }
    }

    fn start_theorem(&self, theorem_name: &str) -> Self::ProveTheoremUI {
        self.progress.inc_length(1);

        IndicatifProveTheoremUI {
            prove_ui: self.clone(),
            name: theorem_name.to_string(),
            progress: None,
        }
    }

    fn start_games(&self) -> Self::ProveGamesUI {
        self.progress.inc_length(1);

        IndicatifProveTheoremUI {
            prove_ui: self.clone(),
            name: "Game Invariants".to_string(),
            progress: None,
        }
    }
}

#[derive(Clone)]
pub struct IndicatifProveTheoremUI<'a, ProveConfig: ProveConfiguration> {
    prove_ui: IndicatifProveUI<'a, ProveConfig>,
    name: String,
    progress: Option<ProgressBar>,
}

impl<'a, ProveConfig> IndicatifProveTheoremUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.prove_ui.println(line)
    }

    fn insert_before(&self, before: &ProgressBar, progress: ProgressBar) -> ProgressBar {
        self.prove_ui.insert_before(before, progress)
    }

    fn tick(&self) {
        self.prove_ui.tick();
        if let Some(progress) = &self.progress {
            progress.tick();
        }
    }

    fn start(&mut self) {
        let new_progress = self.insert_before(&self.prove_ui.progress, ProgressBar::new(0));
        new_progress.set_style(indicatif_style::theorem_bar());
        new_progress.set_message(self.name.clone());
        self.progress = Some(new_progress);
        self.tick();
    }

    fn finish(&self) {
        self.prove_ui.progress.inc(1);
        self.tick();
        if let Some(progress) = &self.progress {
            progress.finish()
        }
    }

    fn skip(&self) {
        self.prove_ui.progress.inc(1);
        self.tick();
        if let Some(progress) = &self.progress {
            progress.finish()
        }
    }
}

impl<'a, ProveConfig> ProveTheoremUI for IndicatifProveTheoremUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGamehopUI = IndicatifProveGamehopUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.prove_ui.println(line)
    }

    fn start(&mut self) {
        self.start();
    }

    fn finish(&self, theorem: &Theorem) {
        self.finish();
        for proof in &theorem.proofs {
            self.prove_ui
                .add_report(PropositionBox::new(&theorem.name, proof).into());
        }
    }
    fn skip(&self) {
        self.skip()
    }

    fn start_gamehop(&self, gamehop: &GameHop) -> Self::ProveGamehopUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopUI {
            theorem_ui: self.clone(),
            name: format!("{gamehop}"),
            progress: None,
            children: Arc::default(),
        }
    }
}
impl<'a, ProveConfig> ProveGamesUI for IndicatifProveTheoremUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGameUI = IndicatifProveGamehopUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.prove_ui.println(line)
    }

    fn start(&mut self) {
        self.start();
    }

    fn finish(&self) {
        self.finish();
    }
    fn skip(&self) {
        self.skip();
    }

    fn start_game(&self, game: &GameInstance) -> Self::ProveGameUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        let name = game.name().to_string();

        IndicatifProveGamehopUI {
            theorem_ui: self.clone(),
            name,
            progress: None,
            children: Arc::default(),
        }
    }
}

#[derive(Clone)]
pub struct IndicatifProveGamehopUI<'a, ProveConfig: ProveConfiguration + Sync + Clone> {
    theorem_ui: IndicatifProveTheoremUI<'a, ProveConfig>,
    name: String,
    progress: Option<ProgressBar>,
    children: Arc<Mutex<Vec<ProgressBar>>>,
}

impl<'a, ProveConfig> IndicatifProveGamehopUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.theorem_ui.println(line)
    }

    fn insert_before(&self, before: &ProgressBar, progress: ProgressBar) -> ProgressBar {
        self.children.lock().unwrap().push(progress.clone());
        self.theorem_ui.insert_before(before, progress)
    }
    fn tick(&self) {
        self.theorem_ui.tick();
        if let Some(progress) = &self.progress {
            progress.tick();
        }
    }
    fn start(&mut self) {
        if let Some(progress) = &self.theorem_ui.progress {
            let new_progress = self.theorem_ui.insert_before(progress, ProgressBar::new(0));
            new_progress.set_style(indicatif_style::gamehop_bar());
            new_progress.set_message(self.name.clone());
            self.progress = Some(new_progress);
            self.tick()
        }
    }

    fn finish(&self) {
        if let Some(progress) = &self.theorem_ui.progress {
            progress.inc(1);
        }
        self.tick();
        if let Some(progress) = &self.progress {
            for child in self.children.lock().unwrap().iter() {
                child.finish_and_clear();
            }
            progress.finish();
        }
    }
}

impl<'a, ProveConfig> ProveGameUI for IndicatifProveGamehopUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGameClaimUI = IndicatifProveGamehopOracleUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.theorem_ui.println(line)
    }

    fn run(mut self, fun: impl FnOnce(&Self) -> Result<()>) -> Result<()> {
        self.start();
        let result = fun(&self);
        self.finish();
        result
    }

    fn start_claim(&self, claim: &ResolvedClaim) -> Self::ProveGameClaimUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopOracleUI {
            gamehop_ui: self.clone(),
            name: claim.name().to_string(),
            progress: None,
            running: Arc::default(),
        }
    }
}

impl<'a, ProveConfig> ProveGamehopUI for IndicatifProveGamehopUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGamehopOracleUI = IndicatifProveGamehopOracleUI<'a, ProveConfig>;
    type ProveGamehopInvariantStartUI = IndicatifProveGamehopOracleUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.theorem_ui.println(line)
    }

    fn is_reduction(&self) {
        if let Some(progress) = &self.theorem_ui.progress {
            progress.inc(1);
        }
        if let Some(progress) = &self.progress {
            progress.set_length(1);
            progress.inc(1);
            progress.finish();
        }
        self.tick()
    }

    fn start(&mut self) {
        self.start();
    }

    fn finish(&self) {
        self.finish();
    }

    fn start_oracle(&self, export: &Export) -> Self::ProveGamehopOracleUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopOracleUI {
            gamehop_ui: self.clone(),
            name: export.name().to_string(),
            progress: None,
            running: Arc::default(),
        }
    }
    fn start_invariant_start(&self, name: String) -> Self::ProveGamehopInvariantStartUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopOracleUI {
            gamehop_ui: self.clone(),
            name,
            progress: None,
            running: Arc::default(),
        }
    }
}

#[derive(Clone)]
pub struct IndicatifProveGamehopOracleUI<'a, ProveConfig: ProveConfiguration + Sync + Clone> {
    gamehop_ui: IndicatifProveGamehopUI<'a, ProveConfig>,
    name: String,
    progress: Option<ProgressBar>,
    running: Arc<Mutex<Vec<String>>>,
}

impl<'a, ProveConfig> IndicatifProveGamehopOracleUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn insert_before(&self, before: &ProgressBar, progress: ProgressBar) -> ProgressBar {
        self.gamehop_ui.insert_before(before, progress)
    }
    fn tick(&self) {
        self.gamehop_ui.tick();
        if let Some(progress) = &self.progress {
            progress.tick();
        }
    }
    fn start(&mut self) {
        if let Some(progress) = &self.gamehop_ui.progress {
            let new_progress = self.insert_before(progress, ProgressBar::new(0));
            new_progress.set_style(indicatif_style::oracle_bar());
            new_progress.set_message(self.name.clone());
            self.progress = Some(new_progress);
            self.tick();
        }
    }

    fn finish(&self) {
        if let Some(progress) = &self.gamehop_ui.progress {
            progress.inc(1);
        }
        self.tick();
    }
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.gamehop_ui.println(line)
    }
    fn add_active(&self, active: &str) {
        let running = {
            if let Ok(mut running) = self.running.lock() {
                running.push(active.to_string());
                running.join(", ")
            } else {
                "".to_string()
            }
        };

        if let Some(progress) = &self.progress {
            progress.set_message(format!("{} (cur: {})", self.name, running));
        }
        self.tick();
    }
    fn remove_active(&self, inactive: &str) {
        let running = {
            if let Ok(mut running) = self.running.lock() {
                running.retain(|x| x != inactive);
                running.join(", ")
            } else {
                "".to_string()
            }
        };

        if let Some(progress) = &self.progress {
            progress.set_message(format!("{} (cur: {})", self.name, running));
        }
        self.tick();
    }
}

impl<'a, ProveConfig> ProveGamehopOracleUI for IndicatifProveGamehopOracleUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGamehopClaimUI = IndicatifProveGamehopClaimUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.println(line)
    }

    fn run(mut self, fun: impl FnOnce(&Self) -> Vec<Result<()>>) -> Vec<Result<()>> {
        self.start();
        let result = fun(&self);
        self.finish();
        result
    }

    fn start_claim(&self, claim: &ResolvedClaim) -> Self::ProveGamehopClaimUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopClaimUI {
            oracle_ui: self.clone(),
            name: claim.name().to_string(),
        }
    }
    fn start_injectivity(&self, claim: &str) -> Self::ProveGamehopClaimUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopClaimUI {
            oracle_ui: self.clone(),
            name: claim.to_string(),
        }
    }
}

impl<'a, ProveConfig> ProveGameClaimUI for IndicatifProveGamehopOracleUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGameOracleUI = IndicatifProveGamehopClaimUI<'a, ProveConfig>;
    type ProveGameInvariantStartUI = IndicatifProveGamehopClaimUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.println(line)
    }

    fn run(mut self, fun: impl FnOnce(&Self) -> Vec<Result<()>>) -> Vec<Result<()>> {
        self.start();
        let result = fun(&self);
        self.finish();
        result
    }

    fn start_oracle(&self, export: &Export) -> Self::ProveGameOracleUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopClaimUI {
            oracle_ui: self.clone(),
            name: export.name().to_string(),
        }
    }

    fn start_invariant_start(&self) -> Self::ProveGameInvariantStartUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopClaimUI {
            oracle_ui: self.clone(),
            name: "!invariant-start!".to_string(),
        }
    }
}

impl<'a, ProveConfig> ProveGamehopInvariantStartUI
    for IndicatifProveGamehopOracleUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    type ProveGamehopClaimUI = IndicatifProveGamehopClaimUI<'a, ProveConfig>;

    fn println(&self, line: &str) -> std::io::Result<()> {
        self.gamehop_ui.println(line)
    }

    fn run(mut self, fun: impl FnOnce(&Self) -> Vec<Result<()>>) -> Vec<Result<()>> {
        self.start();
        let result = fun(&self);
        self.finish();
        result
    }

    fn start_claim(&self, claim: &str) -> Self::ProveGamehopClaimUI {
        if let Some(progress) = &self.progress {
            progress.inc_length(1);
        }
        self.tick();

        IndicatifProveGamehopClaimUI {
            oracle_ui: self.clone(),
            name: claim.to_string(),
        }
    }
}

pub struct IndicatifProveGamehopClaimUI<'a, ProveConfig: ProveConfiguration + Sync + Clone> {
    oracle_ui: IndicatifProveGamehopOracleUI<'a, ProveConfig>,
    name: String,
}

impl<'a, ProveConfig> IndicatifProveGamehopClaimUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn start(&mut self) {
        self.oracle_ui.add_active(&self.name)
    }

    fn success(&self) {
        if let Some(progress) = &self.oracle_ui.progress {
            progress.inc(1);
        }
        self.oracle_ui.remove_active(&self.name)
    }
    fn failure(&self) {
        self.oracle_ui
            .println(&format!(
                "{} {} {} failed",
                console::style("✘").bold().red(),
                self.oracle_ui.name,
                self.name
            ))
            .unwrap();

        if let Some(progress) = &self.oracle_ui.progress {
            progress.inc(1);
        }
        self.oracle_ui.remove_active(&self.name)
    }
}

impl<'a, ProveConfig> ProveGamehopClaimUI for IndicatifProveGamehopClaimUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.oracle_ui.println(line)
    }

    fn run(mut self, fun: impl FnOnce() -> Result<()>) -> Result<()> {
        self.start();
        let result = fun();
        if result.is_err() {
            self.failure();
        } else {
            self.success();
        }
        result
    }
}

impl<'a, ProveConfig> ProveGameOracleUI for IndicatifProveGamehopClaimUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.oracle_ui.println(line)
    }

    fn run(mut self, fun: impl FnOnce() -> Result<()>) -> Result<()> {
        self.start();
        let result = fun();
        if result.is_err() {
            self.failure();
        } else {
            self.success();
        }
        result
    }
}

impl<'a, ProveConfig> ProveGameInvariantStartUI for IndicatifProveGamehopClaimUI<'a, ProveConfig>
where
    ProveConfig: ProveConfiguration + Sync + Clone,
{
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.oracle_ui.println(line)
    }

    fn run(mut self, fun: impl FnOnce() -> Result<()>) -> Result<()> {
        self.start();
        let result = fun();
        if result.is_err() {
            self.failure();
        } else {
            self.success();
        }
        result
    }
}

pub struct IndicatifLatexUI {
    main_ui: IndicatifUI,
}

impl LatexUI for IndicatifLatexUI {
    fn game_iterator<Item>(
        &self,
        iter: impl ExactSizeIterator<Item = Item>,
        caption: String,
    ) -> impl Iterator<Item = Item> {
        let progress = self
            .main_ui
            .multi_progress
            .add(ProgressBar::new(iter.len().try_into().unwrap()));
        progress.set_style(indicatif_style::latex_bar());
        progress.set_message(caption);

        iter.progress_with(progress)
    }
}

pub struct IndicatifGamehopUI {
    main_ui: IndicatifUI,
}

impl GamehopUI for IndicatifGamehopUI {
    fn println(&self, line: &str) -> std::io::Result<()> {
        self.main_ui.println(line)
    }
}

mod indicatif_style {
    use indicatif::ProgressStyle;

    pub(super) fn theorem_bar() -> ProgressStyle {
        ProgressStyle::with_template(
            "[{elapsed_precise}] {bar:80.cyan/blue} {pos:>3}/{len:3} {msg}",
        )
        .unwrap()
        .progress_chars("#>-")
    }

    pub(super) fn gamehop_bar() -> ProgressStyle {
        ProgressStyle::with_template(
            "[{elapsed_precise}] {bar:80.yellow/white} {pos:>3}/{len:3} {msg}",
        )
        .unwrap()
        .progress_chars("#>-")
    }

    pub(super) fn oracle_bar() -> ProgressStyle {
        ProgressStyle::with_template(
            "[{elapsed_precise}] {bar:80.magenta/white} {pos:>3}/{len:3} {msg}",
        )
        .unwrap()
        .progress_chars("#>-")
    }

    pub(super) fn latex_bar() -> ProgressStyle {
        ProgressStyle::with_template(
            "[{elapsed_precise}] {bar:80.cyan/blue} {pos:>3}/{len:3} {msg}",
        )
        .unwrap()
        .progress_chars("#>-")
    }
}
