//! Published rule metadata owned by this crate.

use googology_types::reasoning::RuleMeta;

/// All declared rules owned by this crate.
pub const RULES: &[RuleMeta] = &[
    RuleMeta {
        id: "fgh/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the fast-growing hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates F_0(n)=n+1, F_{alpha+1}(n)=F_alpha^(n+1)(n) and F_lambda(n)=F_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
    RuleMeta {
        id: "hardy/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the Hardy hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates H_0(n)=n, H_{alpha+1}(n)=H_alpha(n+1) and H_lambda(n)=H_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
    RuleMeta {
        id: "sgh/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the slow-growing hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates G_0(n)=0, G_{alpha+1}(n)=G_alpha(n)+1 and G_lambda(n)=G_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
];
