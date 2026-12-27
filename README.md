# Wilf equivalence of length-four patterns on 010-avoiding inversion sequences

[Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25649644) · [GitHub](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4) · [Classification table](classes.tsv) · [Lean entry point](lean/Wilf.lean) · [Chinese guide](README_zh.md)

Each four-letter word is reduced by rank, starting at zero and preserving ties. Occurrences are counted by increasing choices of positions. We always restrict the ambient set to inversion sequences avoiding 010.

The 75 standard patterns give 53 ordinary and 59 strong Wilf classes. A single avoidance count at length 12 decides the former. At length 10, the full occurrence distribution, the two counts for one and two occurrences, or the sum of any fixed integer power of order at least two each decides the latter. The same exponent must be used for both patterns. The two lengths are sharp even for tests allowed all shorter lengths.

The paper gives the all-length constructions in Sections 3–5. The finite distinctions use exact integers. The matching in Sections 7–8 is an alternative computational explanation of the difference of three. Lean proves that difference and its minimality using a different recurrence. The [computational supplement](supplement.md) records two separate consequences of the longer distribution tables, outside the Lean verification.

## Scope of this supplement

Jing Wang. *Wilf Equivalence of Length-Four Patterns on 010-Avoiding Inversion Sequences: Formal Proofs in Lean 4*. Zenodo, v1.0.0 (2026). [Version DOI](https://doi.org/10.5281/zenodo.25649644) · [Tagged release](https://github.com/Jin-cpu/wilf-010-inversion-sequences-lean4/releases/tag/v1.0.0) · [Concept DOI](https://doi.org/10.5281/zenodo.25649643).

The version DOI identifies the archived Lean proofs, primary data, enumeration code and records. This local supplement for the revised paper adds [the four-way refinement](refinement/by-010-100.tsv) in Section 6.2 and a check of the original build reports. The refinement is an independent calculation outside the Lean proof. The GitHub and Zenodo archives for v1.0.0 contain the earlier manuscript.

## Lean 4.36.0

The development imports only `Init` and local files. Extract the package into a new directory. With Python 3.10 or later and the pinned Lean toolchain available, run the following from the package root.

```text
cd lean
python -B check.py --plan
python -B check.py --replay
```

For ordinary equivalence alone use `python -B check.py --target Wilf.Classification --replay`. All invocations are sequential. On Windows the wrapper caps each process tree at 4,096 MiB and each separate build or replay at 360 seconds. On other systems the script uses a single-thread environment without the Windows job object. The complete run takes longer than a single step. The 108 files under `lean/Wilf/` are individually replayed against their imports. The root `lean/Wilf.lean` contains only imports, documentation and 27 axiom queries. It is built last.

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
- `check_table1.py --pdf PATH` additionally uses PyMuPDF and the [publisher's original PDF](https://dergipark.org.tr/en/download/article-file/5248148). All 596 entries in the 57 published rows agree. The supplemented table covers 60 patterns through length 12. The publisher's PDF is separate from the research archive.

## Data and files

Read pattern columns as text to preserve initial zeros. In `classes.tsv` the two class fields list every member, and `score10` denotes twice the count for one occurrence plus the count for two. `table1.tsv` records each published row's page and last available length. A zero in `published_through` identifies an additional row. `hist10.tsv` and `histograms.json` store coefficients in increasing degree order with trailing zeros suppressed. The JSON keys are first the length, then the four-digit pattern. `explore.html` is a standalone Chinese-language lookup page.

For the recorded independent enumeration, run `python -B weights.py --independent evidence/independent.tsv`. All files covered by the checksums are listed in `SHA256SUMS.txt`. The receipt files in `evidence/checks` record earlier runs on the same mathematical sources and the added checks of the refinement and proof records. The [MIT license](LICENSE) from the archived software accompanies this supplement.

The Chinese [HTML companion](wilf010.html) supplies the printed table checked by `verify.py`.
