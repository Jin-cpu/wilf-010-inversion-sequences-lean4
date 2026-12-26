// Second direct check of all 975 histograms. Rust 2021, no crates.
// Run: rustc --edition=2021 -O independent.rs -o independent
//      ./independent > independent.tsv
//      python -B weights.py --independent independent.tsv
//
// No input files. For each word start counting again from zero using four
// nested loops over the positions. Ids use all 4^4 slots, including the
// unused slots. Decode the 75 standard ids only when emitting the results.

const N: usize = 12;
const TYPES: usize = 256;
const BINS: usize = 496;
type Table = [[u32; BINS]; TYPES];

fn rank4(a: [usize; 4]) -> usize {
    let mut s = 0u32;
    for x in a { s |= 1u32 << x; }
    a.into_iter().fold(0, |t,x| t * 4 + (s & ((1u32 << x)-1)).count_ones() as usize)
}

fn positions(w: &[usize], code: &[u8], out: &mut Table, ids: &[usize]) {
    let mut count = [0u16; TYPES];
    for l in 3..w.len() {
        for k in 2..l {
            for j in 1..k {
                for i in 0..j {
                    let pos = ((w[i]*N + w[j])*N + w[k])*N + w[l];
                    count[code[pos] as usize] += 1;
                }
            }
        }
    }
    for &id in ids {
        out[id][count[id] as usize] += 1;
    }
}

fn visit(n: usize, w: &mut [usize;N], code: &[u8], h: &mut [Table], ids: &[usize]) {
    positions(&w[..n],code,&mut h[n],ids);
    if n==N {return;}
    'candidate: for x in 0..=n {
        // Does x occur before a value larger than x in the prefix?
        let mut seen=false;
        for &y in &w[..n] {
            if seen && y>x {continue 'candidate;}
            seen |= y==x;
        }
        w[n]=x;
        visit(n+1,w,code,h,ids);
    }
}

fn main() {
    let code: Vec<u8>=(0..N.pow(4)).map(|i| rank4([i/N/N/N, i/N/N%N, i/N%N, i%N]) as u8).collect();
    let ids: Vec<usize>=(0..TYPES).filter(|&i| rank4([i/64,i/16%4,i/4%4,i%4])==i).collect();
    assert_eq!(ids.len(),75);
    let mut h=vec![[[0u32;BINS];TYPES];N+1];
    visit(0,&mut [0;N],&code,&mut h,&ids);
    println!("n\tpattern\tcoefficients_from_zero");
    for (n,t) in h.iter().enumerate() {
        for &i in &ids {
            let p=format!("{}{}{}{}",i/64,i/16%4,i/4%4,i%4);
            let a=&t[i];
            let last=a.iter().rposition(|x| *x!=0).unwrap();
            let row=a[..=last].iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
            println!("{n}\t{p}\t{row}");
        }
    }
}
