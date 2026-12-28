//! 生成 08 号任务书 D1 的两对深渊图样张与原始摘要。
//!
//! 用法（仓库根目录）：
//! `cargo run --offline -p googology-presentation --example abyss_first_batch -- documentation/abyss`

use std::path::PathBuf;

use googology_presentation::diagram::{AbyssView, abyss_with};
use googology_types::system::SystemId;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let out = std::env::args().nth(1).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("documentation/abyss"));
    std::fs::create_dir_all(&out)?;
    let a_term = "1,4,7,10,7,9,4,7,9,13,17,21,17,19,5";
    let b_term = "(0,0,0)(1,1,1)(2,2,2)(2,2,0)(3,3,1)(4,2,0)(5,3,1)(3,3,1)";
    let jobs = [
        ("0y-15", SystemId::ZeroY, a_term, AbyssView::Numbers),
        ("bms-15", SystemId::ZeroY, a_term, AbyssView::Matrix),
        ("bms-8", SystemId::Bms, b_term, AbyssView::Matrix),
        ("0y-8", SystemId::Bms, b_term, AbyssView::Numbers),
    ];
    for (name, system, term, view) in jobs {
        let report = abyss_with(system, term, Some(view), None).map_err(|error| format!("{name}: {error}"))?;
        std::fs::write(out.join(format!("{name}.svg")), &report.svg)?;
        let summary = serde_json::to_string_pretty(&report.summary)?;
        std::fs::write(out.join(format!("{name}.json")), format!("{summary}\n"))?;
        println!(
            "{name}: {} bytes svg, nodes {}, edges {}, legs {}",
            report.svg.len(),
            report.summary.nodes,
            report.summary.edges,
            report.summary.abyss.as_ref().map_or(0, |abyss| abyss.legs)
        );
    }
    Ok(())
}
