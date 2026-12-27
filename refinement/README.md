# Refinement by 010 and 100

This directory supplements Table 3 in the revised paper. For each length from 0 through 12, `by-010-100.tsv` counts inversion sequences avoiding the indicated length-four pattern. The remaining four columns refer to the presence of the triples 010 and 100. Read all pattern labels as text.

| 010 | 100 | Column | Avoid 3012 at length 12 | Avoid 3201 at length 12 | Difference |
|---|---|---|---:|---:|---:|
| Absent | Absent | neither | 4,132,936 | 4,132,936 | 0 |
| Absent | Present | only100 | 2,618,366 | 2,618,363 | +3 |
| Present | Absent | only010 | 88,383,738 | 88,383,738 | 0 |
| Present | Present | both | 325,260,252 | 325,260,255 | −3 |
| All | All | Total | 420,395,292 | 420,395,292 | 0 |

Adding the first two rows gives 6,751,302 and 6,751,299. The equality in the first and third rows holds at every length by the conservative restrictions in [Callan, Jelínek and Mansour](https://doi.org/10.37236/11603), Corollaries 16 and 20 and Observation 19, followed by subtraction. The numerical table and the three unmatched words were checked outside Lean. The ordinary avoidance counts and first difference have separate Lean proofs.

Run these commands from the directory containing `table1.tsv` with assertions enabled.

```text
python -B refinement/check_cells.py
python -B refinement/check_cells.py --rust
```

The first command uses Python 3.10+ with no third-party packages. The second also requires rustc with support for edition 2021. Its executable is created in a temporary directory. Both commands leave the source and tables unchanged.

- `check_prefix.py` counts each avoided pattern independently, with neither, either or both triple restrictions. It merges prefixes with identical information about future completions. `conservative.py` obtains the four disjoint groups by inclusion and exclusion and checks the underlying index choices through length 8.
- `direct_cells.rs` traverses the entire tree of inversion sequences, without pruning or merging. For each possible last letter it remembers whether an earlier pair or triple would complete one of the five patterns. Its direct inequalities are given in the source. All 479,001,600 leaves at length 12 contribute to the checks.
- `check_cells.py` compares all 156 values, checks the two rows with 010 absent against the avoidance census and verifies the small counterexample and the three unmatched sequences. The stored TSV has a third avoided pattern, 3210, for comparison.
