// Direct enumeration of inversion sequences of every length from 0 to 12.
// No pruning and no merging of prefixes. Each bit mask records the possible
// last letters that complete one pattern in an extension of the current word.
// Compile with rustc -O --edition=2021 direct_cells.rs
const N: usize = 12;
const FULL: u16 = (1u16 << N) - 1;
type Rows = [[[u64; 4]; 3]; N + 1];

fn visit(w: &mut [usize; N], n: usize, masks: [u16; 5], rows: &mut Rows) {
    // Masks in order 010, 100, 3012, 3201, 3210.
    for x in 0..=n {
        let bit = 1u16 << x;
        let hit = masks.map(|m| (m & bit) != 0);
        let group = 2 * hit[0] as usize + hit[1] as usize;
        for p in 0..3 {
            rows[n + 1][p][group] += (!hit[p + 2]) as u64;
        }
        if n + 1 == N { continue; }
        let mut next = masks;
        for r in 0..5 {
            if hit[r] { next[r] = FULL; } // An occurrence persists.
        }
        // Check every earlier letter a and every earlier ordered pair a,b.
        // For a possible future final letter y the tests are
        // 010: a=y<x, 100: x=y<a, 3012: b<x<y<a,
        // 3201: x<y<b<a, 3210: y<x<b<a.
        for (i, &a) in w[..n].iter().enumerate() {
            if a < x { next[0] |= 1 << a; }
            if a <= x { continue; }
            next[1] |= bit;
            for &b in &w[i+1..n] {
                if b < x {
                    next[2] |= (1u16 << a) - (bit << 1);
                } else if x < b && b < a {
                    next[3] |= (1u16 << b) - (bit << 1);
                    next[4] |= bit - 1;
                }
            }
        }
        w[n] = x;
        visit(w, n + 1, next, rows);
    }
}

fn main() {
    let mut rows: Rows = [[[0; 4]; 3]; N + 1];
    rows[0] = [[1, 0, 0, 0]; 3];
    visit(&mut [0; N], 0, [0; 5], &mut rows);
    println!("n\tavoided\tneither\tonly100\tonly010\tboth");
    for (n, counts) in rows.iter().enumerate() {
        for (pat, [u,v,w,z]) in [3012,3201,3210].iter().zip(counts) {
            println!("{n}\t{pat}\t{u}\t{v}\t{w}\t{z}");
        }
    }
}
