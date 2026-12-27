# Wilf equivalence of length-four patterns on 010-avoiding inversion sequences

Jing Wang · North China Electric Power University · 220261020419@ncepu.edu.cn

[Manuscript (PDF)](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/download/v1.2.0/manuscript.pdf) · [Release v1.2.0](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.2.0) · [Zenodo Concept DOI](https://doi.org/10.5281/zenodo.25649643) · [Classification table](classes.tsv) · [Lean entry point](lean/Wilf.lean) · [中文指南](README_zh.md)

Each four-letter word is reduced by rank, starting at zero and preserving ties. Occurrences are counted by increasing choices of positions. We always restrict the ambient set to inversion sequences avoiding 010.

The 75 standard patterns give 53 ordinary and 59 strong Wilf classes. A single avoidance count at length 12 decides the former. At length 10, the full occurrence distribution, the two counts for one and two occurrences, or the sum of any fixed integer power of order at least two each decides the latter. The same exponent must be used for both patterns. The two lengths are sharp even for tests allowed all shorter lengths.

The paper gives the all-length constructions in §§2.1–2.4. The finite distinctions use exact integers. The matching in §3.3 is an alternative computational explanation of the difference of three. Lean proves that difference and its minimality using a different recurrence. The [computational supplement](supplement.md) records two separate consequences of the longer distribution tables, outside the Lean verification.

## Citation and files

Jing Wang. *Wilf Equivalence of Length-Four Patterns on 010-Avoiding Inversion Sequences: Formal Proofs in Lean 4*. Software and data, [v1.2.0](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.2.0) (2026). [Zenodo Concept DOI: 10.5281/zenodo.25649643](https://doi.org/10.5281/zenodo.25649643) covers all versions. The tag fixes the exact version cited in reference [7].

The full [tagged source](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/tree/v1.2.0) and `Wilf-010-revised.zip` share one layout. The paper, LaTeX source, `readback.py`, verification notes, literature notes and code are at the root. The `archive/` directory separates the earlier Chinese drafts and historical archive checks from this edition. Neither the classification tests nor the PDF checks require a draft.

The release also supplies `Wilf-010-code-data.zip`, a subset with the same relative paths and its own manifest. It includes [the four-way refinement](refinement/by-010-100.tsv) in §3.2, checked independently of Lean. Open [explore.html](explore.html) offline to compare two patterns. The page uses Chinese text with English labels and verdicts.

From a clean extraction run `sha256sum -c SHA256SUMS.txt` before building. For the full source, `python -B readback.py` requires PyMuPDF and checks the PDF against the tables and source. To typeset it again, use `tectonic manuscript.tex` in a separate copy. The computed PDF bytes may vary with fonts, toolchain and timestamps.

## Lean 4.36.0

The development imports only `Init` and local files. Extract the package into a new directory. With Python 3.10 or later and the pinned Lean toolchain available, run the following from the package root.

```text
cd lean
python -B check.py --plan
python -B check.py --replay
```

For ordinary equivalence alone use `python -B check.py --target Wilf.Classification --replay`. All invocations are sequential. Each build or replay has a 360-second timeout by default (`--timeout SECONDS`). Windows also limits the process tree to 4,096 MiB. On POSIX the timeout applies to the Lake command. Replay uses `leanchecker`, Lean 4’s bundled kernel replay tool. The complete run takes longer than a single step. The 108 files under `lean/Wilf/` are individually replayed against their imports. The root `lean/Wilf.lean` contains only imports, documentation and 27 axiom queries. It is built last.

| Result | Declaration |
|---|---|
| Ordinary classes and quotient size | `Wilf.Quad.classification` and `Wilf.Quad.exactly53` |
| Ordinary test, sharp length and prefix | `Wilf.Quad.criterion`, `least_test` and `prefix_iff` |
| First difference and exact gap | `Wilf.Quad.first_difference` and `Wilf.Quad.diff12` |
| Avoidance vectors from 0 through 12 | `Wilf.Quad.all_thirteen` |
| Joint cells for 3012 and 3201 | `Wilf.Joint.all_cells` and `Wilf.Joint.cells12` |
| Strong classes and quotient size | `Wilf.Quad.strong_classification` and `Wilf.Quad.exactly59` |
| Strong test and sharp length | `Wilf.Quad.strong_two`, `least_strong` and `strong_prefix_iff` |
| Failure of any single bin at length 10 | `Wilf.Quad.one_bin_fails` |
| Complete coefficient records at length 10 | `Wilf.Polys.locatePoly` |
| Difference polynomial, coefficient by coefficient | `Wilf.Polys.coeff_difference` |
| Moment test and its range | `Wilf.Quad.power_criterion`, `words_criterion` and `least_power` |
| Ordered pairs of distinct occurrences | `Wilf.Quad.pairs_criterion` and `orderedPairs_words` |
| Executable tests | `Wilf.Quad.equivalentB_iff` and `Wilf.Quad.strongB_iff` |

Unqualified names in a row use the namespace of the first name. For an example after building, save the following in a separate file in `lean/` and check it with `lake env lean Example.lean`.

```lean
import Wilf
open Wilf
example : (⟨2,2,0,1⟩ : Quad).WilfEq ⟨2,2,1,0⟩ := by decide +kernel
example : ¬ (⟨2,2,0,1⟩ : Quad).StrongEq ⟨2,2,1,0⟩ := by decide +kernel
#check Wilf.Quad.words_criterion
```

The table entries are proved by kernel computations or transported by the all-length equivalences. No external numerical file serves as an assumption. The accepted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The release includes no compiled objects.

## Independent checks

Run from the package root with assertions enabled. The following commands require only the Python standard library.

```text
python -B audit_proofs.py
python -B audit_data.py
python -B refinement/check_cells.py
python -B verify.py
python -B occurrences.py
python -B reduced.py --test 12
python -B positional.py 12
python -B weights.py
```

- `audit_proofs.py` compares the local source fingerprint with the recorded clean build and checks 217 build and replay logs, including 223 distinct axiom reports. Run the Lean commands above for a fresh replay.
- `refinement/check_cells.py` verifies all 39 rows of the refinement through length 12. Add `--rust` to reproduce the direct traversal of all 12! inversion sequences with the Rust compiler. [Methods](refinement/README.md).
- `audit_data.py` compares the source tables, TSV files and embedded lookup data. It checks transcription. It does not compile any theorem.
- `verify.py` rebuilds the avoidance census, compares it with direct enumeration for the sixth pair, tests all patterns via permutations through length 8 and checks the bijections through length 9. Its companion modules are `classify.py`, `direct.py` and `bijections.py`.
- `occurrences.py` visits every choice of four positions through length 10 and checks the coefficient and power-sum tests. `reduced.py` checks the reduced cases and, with the option shown, all words in the two one-sided cells through length 12.
- `positional.py` recomputes all 975 distributions through length 12 by batching fourth-letter choices. `weights.py` verifies the separate computational supplement. For a second implementation see the instructions there.
- `python -B check_table1.py --pdf PATH` additionally uses PyMuPDF and the [publisher's original PDF](https://dergipark.org.tr/en/download/article-file/5248148). All 596 entries in the 57 published rows agree. The supplemented table covers 60 patterns through length 12. The publisher's PDF is separate from the research archive.

## Data and files

Read pattern columns as text to preserve initial zeros. In `classes.tsv` the two class fields list every member, and `score10` denotes twice the count for one occurrence plus the count for two. `table1.tsv` records each published row's page and last available length. A zero in `published_through` identifies an additional row. `hist10.tsv` and `histograms.json` store coefficients in increasing degree order with trailing zeros suppressed. The JSON keys are first the length, then the four-digit pattern.

For the recorded independent enumeration, run `python -B weights.py --independent evidence/independent.tsv`. All files covered by the checksums are listed in `SHA256SUMS.txt`. The receipt files in `evidence/checks` record earlier runs on the same mathematical sources and the added checks of the refinement and proof records. The [MIT license](LICENSE) from the archived software accompanies this supplement.
