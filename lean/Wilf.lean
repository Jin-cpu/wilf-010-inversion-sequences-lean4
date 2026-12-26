import Wilf.Lookup
import Wilf.Cells
import Wilf.Data
import Wilf.StrongLookup
import Wilf.OneBin
import Wilf.WordSums

/-! Entry points for ordinary and occurrence-distribution Wilf equivalence
on 010-avoiding inversion sequences. See README_zh.md and README.md. -/

#print axioms Wilf.Quad.classification
#print axioms Wilf.Quad.exactly53
#print axioms Wilf.Quad.criterion
#print axioms Wilf.Quad.least_test
#print axioms Wilf.Quad.prefix_iff
#print axioms Wilf.Quad.first_difference
#print axioms Wilf.Quad.diff12
#print axioms Wilf.Joint.all_cells
#print axioms Wilf.Joint.cells12
#print axioms Wilf.Quad.all_thirteen
#print axioms Wilf.Quad.equivalentB_iff
#print axioms Wilf.Quad.strong_classification
#print axioms Wilf.Quad.exactly59
#print axioms Wilf.Quad.strong_two
#print axioms Wilf.Quad.strong_criterion
#print axioms Wilf.Quad.least_strong
#print axioms Wilf.Quad.strong_prefix_iff
#print axioms Wilf.Quad.one_bin_fails
#print axioms Wilf.Quad.strongB_iff
#print axioms Wilf.Polys.locatePoly
#print axioms Wilf.Polys.coeff_difference
#print axioms Wilf.Quad.second_difference
#print axioms Wilf.Quad.power_criterion
#print axioms Wilf.Quad.pairs_criterion
#print axioms Wilf.Quad.least_power
#print axioms Wilf.Quad.words_criterion
#print axioms Wilf.Quad.orderedPairs_words
