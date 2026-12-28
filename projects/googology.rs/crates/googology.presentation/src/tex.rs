//! 已解析项的 TeX 渲染。
//!
//! 输出是不含 `$...$` 或 `\[...\]` 的数学片段，因此
//! 由宿主选择 KaTeX、MathJax 或其他渲染器。解析与规范化
//! 仍与核心其余部分一样经由相同的系统规则运行。

use googology_ordinal::{bocf, cnf, mocf, nat, veblen};
use googology_rewrite::{bms, goodstein, hydra, omega_y, one_y, prss, pss, y};
use googology_types::{error::Result, system::SystemId};

/// 将一个已解析项渲染为 TeX 片段。
pub fn render(system: SystemId, term: &str) -> Result<String> {
    match system {
        SystemId::Nat => Ok(nat::NatTerm::parse(term)?.display()),
        SystemId::Cnf => Ok(cnf_tex(&cnf::parse(term)?)),
        SystemId::Bms => Ok(bms_tex(&bms::parse(term)?)),
        SystemId::Veblen => Ok(veblen_tex(&veblen::parse(term)?)),
        SystemId::Bocf => Ok(bocf_tex(&bocf::parse(term)?)),
        SystemId::Mocf => Ok(mocf_tex(&mocf::parse(term)?)),
        SystemId::Hydra => Ok(hydra_tex(&hydra::parse(term)?)),
        SystemId::Goodstein => Ok(goodstein_tex(&goodstein::parse(term)?)),
        SystemId::Pss => Ok(pss_tex(&pss::parse(term)?)),
        SystemId::Prss => Ok(prss_tex(&prss::parse(term)?)),
        SystemId::ZeroY => Ok(zero_y_tex(&y::parse(term)?)),
        SystemId::OneY => Ok(prss_tex(&prss::Prss { entries: one_y::parse(term)?.entries })),
        SystemId::OmegaY => Ok(prss_tex(&prss::Prss { entries: omega_y::parse(term)?.entries })),
    }
}

fn zero_y_tex(term: &y::ZeroY) -> String {
    if term.is_empty() {
        return "0".to_string();
    }
    let entries = term.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
    format!("\\left({entries}\\right)")
}

fn pss_tex(term: &pss::Pss) -> String {
    let top = term.columns.iter().map(|column| column[0].to_string()).collect::<Vec<_>>().join(" & ");
    let bottom = term.columns.iter().map(|column| column[1].to_string()).collect::<Vec<_>>().join(" & ");
    format!("\\begin{{pmatrix}}{top} \\\\ {bottom}\\end{{pmatrix}}")
}

fn prss_tex(term: &prss::Prss) -> String {
    if term.entries.is_empty() {
        return "0".to_string();
    }
    let entries = term.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
    format!("\\left({entries}\\right)")
}

fn goodstein_tex(term: &goodstein::Goodstein) -> String {
    format!("g_{{{}}}\\left({}\\right)", term.base, cnf_tex(&term.value))
}

fn hydra_tex(term: &hydra::Hydra) -> String {
    fn node_tex(node: &hydra::Node) -> String {
        let children = node.children.iter().map(node_tex).collect::<String>();
        format!("\\left({children}\\right)")
    }
    node_tex(&term.root)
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
        }
        else {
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

fn mocf_tex(term: &mocf::Mocf) -> String {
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
        }
        else {
            parts.push(mocf_principal_tex(&term.terms[position]));
            position += 1;
        }
    }
    parts.join(" + ")
}

fn mocf_principal_tex(term: &mocf::Principal) -> String {
    match term {
        mocf::Principal::Omega => "\\Omega".to_string(),
        mocf::Principal::OmegaPower(height) => format!("\\Omega^{{{height}}}"),
        mocf::Principal::OmegaExp(exp) => {
            if exp.is_zero() {
                "1".to_string()
            }
            else if exp.is_one() {
                "\\omega".to_string()
            }
            else {
                format!("\\omega^{{{}}}", mocf_tex(exp))
            }
        }
        mocf::Principal::Psi(argument) => format!("\\psi({})", mocf_tex(argument)),
    }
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
        }
        else {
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

/// 渲染一个 Cantor 范式项。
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

/// 将矩阵渲染为按行组织的 `pmatrix`；零高度矩阵保持字面形式。
fn bms_tex(matrix: &bms::Matrix) -> String {
    if matrix.columns.is_empty() {
        return "0".to_string();
    }
    let height = matrix.height();
    if height == 0 {
        return matrix.columns.iter().map(|_| "\\left(\\right)").collect::<Vec<_>>().join("");
    }
    let rows = (0..height)
        .map(|row| matrix.columns.iter().map(|column| column[row].to_string()).collect::<Vec<_>>().join(" & "))
        .collect::<Vec<_>>()
        .join(" \\\\ ");
    format!("\\begin{{pmatrix}}{rows}\\end{{pmatrix}}")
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
        assert_eq!(
            render(SystemId::Bms, "(0,0)(1,1)(2,1)").unwrap(),
            "\\begin{pmatrix}0 & 1 & 2 \\\\ 0 & 1 & 1\\end{pmatrix}"
        );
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

    #[test]
    fn renders_madore_terms() {
        assert_eq!(render(SystemId::Mocf, "ψ(Ω)").unwrap(), "\\psi(\\Omega)");
        assert_eq!(render(SystemId::Mocf, "Ω^2 + ω + 1").unwrap(), "\\Omega^{2} + \\omega + 1");
        assert_eq!(render(SystemId::Mocf, "ψ(Ω+1)").unwrap(), "\\psi(\\Omega + 1)");
        assert_eq!(render(SystemId::Mocf, "omega^(Omega+1)").unwrap(), "\\omega^{\\Omega + 1}");
    }

    #[test]
    fn renders_hydra_trees() {
        assert_eq!(render(SystemId::Hydra, "()").unwrap(), "\\left(\\right)");
        assert_eq!(render(SystemId::Hydra, "(())").unwrap(), "\\left(\\left(\\right)\\right)");
        assert_eq!(render(SystemId::Hydra, "(()(()))").unwrap(), "\\left(\\left(\\left(\\right)\\right)\\right)");
    }

    #[test]
    fn renders_goodstein_hereditary_terms() {
        assert_eq!(render(SystemId::Goodstein, "g[2](ω + 1)").unwrap(), "g_{2}\\left(\\omega + 1\\right)");
        assert_eq!(render(SystemId::Goodstein, "g[4](3)").unwrap(), "g_{4}\\left(3\\right)");
    }

    #[test]
    fn renders_pair_sequences() {
        assert_eq!(render(SystemId::Pss, "(0,0)(1,1)").unwrap(), "\\begin{pmatrix}0 & 1 \\\\ 0 & 1\\end{pmatrix}");
        assert_eq!(render(SystemId::Pss, "0").unwrap(), "\\begin{pmatrix}0 \\\\ 0\\end{pmatrix}");
    }
}
