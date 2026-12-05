//! TeX rendering of parsed terms.
//!
//! The output is a mathematical fragment without `$...$` or `\[...\]`, so the
//! host chooses KaTeX, MathJax or another renderer. Parsing and normalization
//! still run through the same system rules as the rest of the core.

use crate::error::Result;
use crate::systems::{SystemId, bms, bocf, cnf, nat, veblen};

/// Renders one parsed term as a TeX fragment.
pub fn render(system: SystemId, term: &str) -> Result<String> {
    match system {
        SystemId::Nat => Ok(nat::NatTerm::parse(term)?.display()),
        SystemId::Cnf => Ok(cnf_tex(&cnf::parse(term)?)),
        SystemId::Bms => Ok(bms_tex(&bms::parse(term)?)),
        SystemId::Veblen => Ok(veblen_tex(&veblen::parse(term)?)),
        SystemId::Bocf => Ok(bocf_tex(&bocf::parse(term)?)),
    }
}

fn bocf_tex(term: &bocf::Bocf) -> String {
    if let Some(value) = term.finite_value() {
        return value.to_string();
    }
    let mut parts = Vec::new();
    let mut position = 0;
    while position < term.terms.len() {
        if term.terms[position].is_one() {
            let start = position;
            while position < term.terms.len() && term.terms[position].is_one() {
                position += 1;
            }
            parts.push((position - start).to_string());
        } else {
            parts.push(bocf_principal_tex(&term.terms[position]));
            position += 1;
        }
    }
    parts.join(" + ")
}

fn bocf_principal_tex(term: &bocf::Principal) -> String {
    if term.is_one() {
        return "1".to_string();
    }
    format!("\\psi_{{{}}}({})", term.nu.tex(), bocf_tex(&term.arg))
}

fn veblen_tex(term: &veblen::Veblen) -> String {
    if let Some(value) = term.finite_value() {
        return value.to_string();
    }
    let mut parts = Vec::new();
    let mut position = 0;
    while position < term.terms.len() {
        if term.terms[position].is_one() {
            let start = position;
            while position < term.terms.len() && term.terms[position].is_one() {
                position += 1;
            }
            parts.push((position - start).to_string());
        } else {
            parts.push(veblen_principal_tex(&term.terms[position]));
            position += 1;
        }
    }
    parts.join(" + ")
}

fn veblen_principal_tex(term: &veblen::Principal) -> String {
    if term.is_one() {
        return "1".to_string();
    }
    format!("\\varphi_{{{}}}({})", veblen_tex(&term.index), veblen_tex(&term.arg))
}

/// Renders a Cantor normal form term.
fn cnf_tex(term: &cnf::Cnf) -> String {
    if term.terms.is_empty() {
        return "0".to_string();
    }
    term.terms.iter().map(cnf_term_tex).collect::<Vec<_>>().join(" + ")
}

fn cnf_term_tex(term: &cnf::Term) -> String {
    if term.exp.is_zero() {
        return term.coeff.to_string();
    }
    let base = if term.exp.is_one() { "\\omega".to_string() } else { format!("\\omega^{{{}}}", cnf_tex(&term.exp)) };
    if term.coeff == 1 { base } else { format!("{base} \\cdot {}", term.coeff) }
}

/// Renders a matrix as a one-row `pmatrix`; zero-height matrices stay literal.
fn bms_tex(matrix: &bms::Matrix) -> String {
    if matrix.columns.is_empty() {
        return "0".to_string();
    }
    if matrix.columns.iter().all(Vec::is_empty) {
        return matrix.columns.iter().map(|_| "\\left(\\right)").collect::<Vec<_>>().join("");
    }
    let entries = matrix
        .columns
        .iter()
        .map(|column| column.iter().map(u32::to_string).collect::<Vec<_>>().join(" & "))
        .collect::<Vec<_>>()
        .join(" & ");
    format!("\\begin{{pmatrix}}{entries}\\end{{pmatrix}}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_cnf_with_nested_exponents() {
        assert_eq!(render(SystemId::Cnf, "ω^2 + ω·2 + 7").unwrap(), "\\omega^{2} + \\omega \\cdot 2 + 7");
        assert_eq!(render(SystemId::Cnf, "ω^(ω^2+1)").unwrap(), "\\omega^{\\omega^{2} + 1}");
        assert_eq!(render(SystemId::Cnf, "omega^2 + omega").unwrap(), "\\omega^{2} + \\omega");
        assert_eq!(render(SystemId::Cnf, "0").unwrap(), "0");
    }

    #[test]
    fn renders_matrices_and_finite_integers() {
        assert_eq!(render(SystemId::Bms, "(0)(1)(2)").unwrap(), "\\begin{pmatrix}0 & 1 & 2\\end{pmatrix}");
        assert_eq!(render(SystemId::Bms, "0").unwrap(), "0");
        assert_eq!(render(SystemId::Nat, "0042").unwrap(), "42");
    }

    #[test]
    fn renders_veblen_normal_form() {
        assert_eq!(render(SystemId::Veblen, "φ(1,0)").unwrap(), "\\varphi_{1}(0)");
        assert_eq!(render(SystemId::Veblen, "φ(0,1)+1").unwrap(), "\\varphi_{0}(1) + 1");
        assert_eq!(render(SystemId::Veblen, "φ(0,φ(1,0))").unwrap(), "\\varphi_{1}(0)");
    }

    #[test]
    fn renders_buchholz_terms() {
        assert_eq!(render(SystemId::Bocf, "ψ_0(ψ_1(0))").unwrap(), "\\psi_{0}(\\psi_{1}(0))");
        assert_eq!(render(SystemId::Bocf, "Omega + 1").unwrap(), "\\psi_{1}(0) + 1");
        assert_eq!(render(SystemId::Bocf, "psi_1(psi_1(0))").unwrap(), "\\psi_{1}(\\psi_{1}(0))");
    }
}
