use itertools::Itertools;
use sspverif::{parser::ast::Identifier, proof::Proof};

pub(super) struct PropositionBox<'a> {
    theorem: &'a str,
    proof: &'a Proof<'a>,
}

impl<'a> PropositionBox<'a> {
    pub(super) fn new(theorem: &'a str, proof: &'a Proof) -> Self {
        Self { theorem, proof }
    }

    fn reductions(&self) -> String {
        self.proof
            .reductions()
            .enumerate()
            .map(|(rednum, _red)| format!("R{}", rednum + 1))
            .join(", ")
    }
    fn reduction_advantages(&self) -> impl Iterator<Item = String> + use<'a> {
        self.proof.reductions().enumerate().map(|(rednum, red)| {
            format!(
                "Adv(A->R{}, {}, {})",
                rednum + 1,
                red.right().assumption_game_instance_name().as_str(),
                red.left().assumption_game_instance_name().as_str(),
            )
        })
    }

    fn intro(&self) -> Vec<String> {
        wrap_lines(
            &format!(
                "For all adversaries A, there are reductions {} such that",
                self.reductions()
            ),
            93,
        )
    }

    fn advantages(&self) -> Vec<String> {
        let mut lines = Vec::new();
        let mut red_adv = self.reduction_advantages();
        let leftstring = format!(
            "Adv(A, {}, {}) ",
            self.proof.left_name(),
            self.proof.right_name()
        );
        let padstring = console::pad_str(
            "",
            console::measure_text_width(&leftstring),
            console::Alignment::Left,
            None,
        );

        if let Some(adv) = red_adv.next() {
            lines.push(format!("{leftstring}≤   {}", adv));
        } else {
            lines.push(format!("{leftstring}= 0",));
        }

        lines.extend(red_adv.map(|adv| format!("{padstring}  + {adv}")));

        lines
    }

    fn conclusion(&self) -> Vec<String> {
        let conjectures = self
            .proof
            .conjectures()
            .map(|conj| {
                format!(
                    "{} ~ {}",
                    conj.left_name().as_str(),
                    conj.right_name().as_str()
                )
            })
            .join(", ");

        if conjectures.is_empty() {
            Vec::new()
        } else {
            wrap_lines(&format!("using conjectures {conjectures}"), 93)
        }
    }
}

fn wrap_lines(input: &str, len: usize) -> Vec<String> {
    let mut lines = Vec::new();
    let mut worditer = input.split(' ');

    let mut next = if let Some(first) = worditer.next() {
        first.to_string()
    } else {
        return Vec::new();
    };

    for word in worditer {
        let candidate = format!("{next} {word}");
        if console::measure_text_width(&candidate) < len {
            next = candidate;
        } else {
            lines.push(next);
            next = word.to_string();
        }
    }
    lines.push(next);

    lines
}

impl From<PropositionBox<'_>> for String {
    fn from(val: PropositionBox) -> Self {
        console::style(
            std::iter::once(format!(
                "╔{}╗",
                console::pad_str_with(
                    &format!(" {}: {} ", val.theorem, val.proof.name),
                    95,
                    console::Alignment::Left,
                    None,
                    '═'
                )
            ))
            .chain(val.intro().into_iter().map(|line| {
                format!(
                    "║ {} ║",
                    console::pad_str(&line, 93, console::Alignment::Left, None)
                )
            }))
            .chain(val.advantages().into_iter().map(|line| {
                format!(
                    "║ {} ║",
                    console::pad_str(&line, 93, console::Alignment::Left, None)
                )
            }))
            .chain(val.conclusion().into_iter().map(|line| {
                format!(
                    "║ {} ║",
                    console::pad_str(&line, 93, console::Alignment::Left, None)
                )
            }))
            .chain(std::iter::once(format!(
                "╚{}╝",
                console::pad_str_with("", 95, console::Alignment::Left, None, '═')
            )))
            .join("\n"),
        )
        .green()
        .to_string()
    }
}
