//! Optional extractor for the six-cube Glucose 3 logs. Lean does not trust this tool.
use std::{
    collections::HashMap,
    env,
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
};
fn idx(x: i32) -> usize {
    (x + 520) as usize
}
#[derive(Default)]
struct Db {
    c: Vec<Vec<i32>>,
    w: Vec<Vec<usize>>,
    units: Vec<usize>,
    live: Vec<bool>,
    ops: Vec<Vec<i32>>,
    by: HashMap<Vec<i32>, Vec<usize>>,
}
impl Db {
    fn add(&mut self, c: Vec<i32>, ops: Vec<i32>) {
        let k = self.c.len();
        let mut key = c.clone();
        key.sort_unstable();
        self.by.entry(key).or_default().push(k);
        if c.len() == 1 {
            self.units.push(k)
        } else if !c.is_empty() {
            for &x in &c[0..2] {
                self.w[idx(x)].push(k)
            }
        }
        self.c.push(c);
        self.live.push(true);
        self.ops.push(ops);
    }
    // Negate the target, propagate with two watched literals, then walk
    // backwards from the conflict to retain only necessary premises.
    fn prove(&mut self, c: &[i32]) -> Vec<i32> {
        let mut vals = [false; 1041];
        let mut trace = Vec::new();
        let mut trail = Vec::new();
        for &x in c {
            vals[idx(-x)] = true;
            trail.push(-x)
        }
        let mut conflict = None;
        for &k in &self.units {
            let x = self.c[k][0];
            if vals[idx(-x)] {
                conflict = Some(k);
                break;
            }
            if !vals[idx(x)] {
                vals[idx(x)] = true;
                trail.push(x);
                trace.push((x, k))
            }
        }
        let mut pos = 0;
        while pos < trail.len() && conflict.is_none() {
            let bad = -trail[pos];
            pos += 1;
            let mut i = 0;
            while i < self.w[idx(bad)].len() {
                let k = self.w[idx(bad)][i];
                if !self.live[k] {
                    self.w[idx(bad)].swap_remove(i);
                    continue;
                }
                let row = &mut self.c[k];
                if row[0] == bad {
                    row.swap(0, 1)
                };
                let x = row[0];
                if vals[idx(x)] {
                    i += 1;
                    continue;
                }
                if let Some(j) = (2..row.len()).find(|&j| !vals[idx(-row[j])]) {
                    row.swap(j, 1);
                    self.w[idx(bad)].swap_remove(i);
                    self.w[idx(row[1])].push(k);
                    continue;
                }
                if vals[idx(-x)] {
                    conflict = Some(k);
                    break;
                }
                vals[idx(x)] = true;
                trail.push(x);
                trace.push((x, k));
                i += 1;
            }
        }
        let Some(start) = conflict else { return vec![] };
        let mut needed = [false; 1041];
        for &x in &self.c[start] {
            needed[idx(x)] = true
        }
        let mut ops = vec![start as i32];
        for &(x, k) in trace.iter().rev() {
            if needed[idx(-x)] {
                needed[idx(-x)] = false;
                for &y in &self.c[k] {
                    if y != x {
                        needed[idx(y)] = true
                    }
                }
                ops.push(k as i32);
                ops.push(x)
            }
        }
        ops
    }
}
fn main() {
    let path = env::args().nth(1).expect("input path");
    let retain = env::args().nth(2).expect("clause retention limit").parse::<usize>().unwrap();
    let mut db = Db::default();
    db.w.resize(1041, Vec::new());
    db.add(vec![], vec![]);
    let mut base = 0;
    let mut unproven = 0;
    for l in BufReader::new(File::open(&path).unwrap()).lines() {
        let line = l.unwrap();
        if line.starts_with('s') {
            base = db.c.len();
            continue;
        }
        let mut c: Vec<i32> = line.split_whitespace().filter(|&s| s != "d" && s != "0").map(|s| s.parse().unwrap()).collect();
        if line.starts_with('d') {
            c.sort_unstable();
            if let Some(k) = db.by.get_mut(&c).and_then(|v| v.pop()) {
                if k >= base && c.len() > retain {
                    db.live[k] = false
                }
            }
            continue;
        }
        let ops = if base > 0 { db.prove(&c) } else { vec![] };
        if base > 0 && ops.is_empty() {
            if unproven < 3 {
                eprintln!("unproved {} {:?}", db.c.len(), c);
            }
            unproven += 1
        }
        db.add(c, ops)
    }
    let mut used = vec![false; db.c.len()];
    let last = db.c.len() - 1;
    assert!(db.c[last].is_empty());
    used[last] = true;
    let mut steps = 0;
    let mut bad = 0;
    for i in (base..db.c.len()).rev() {
        if !used[i] {
            continue;
        }
        if db.ops[i].is_empty() {
            if bad < 3 {
                eprintln!("bad {} {:?}", i, db.c[i]);
            }
            bad += 1;
            continue;
        }
        steps += db.ops[i].len() / 2;
        for j in std::iter::once(0).chain((1..db.ops[i].len()).step_by(2)) {
            used[db.ops[i][j] as usize] = true
        }
    }
    eprintln!(
        "{} base {} total {} unproven {} needed {} bad {} res {}",
        path,
        base,
        last,
        unproven,
        used.iter().filter(|x| **x).count(),
        bad,
        steps
    );
    assert_eq!(bad, 0, "non-RUP step required for the conflict");
    let mut out = BufWriter::new(File::create(path + ".ops").unwrap());
    for i in 1..db.c.len() {
        if !used[i] {
            continue;
        }
        write!(out, "{}", i).unwrap();
        for x in &db.ops[i] {
            write!(out, " {}", x).unwrap()
        }
        writeln!(out).unwrap()
    }
}
