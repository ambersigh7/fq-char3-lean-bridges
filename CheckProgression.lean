import ProgressionBridge

open FqChar3ExpChowla
open FqChar3ExpChowla.Community
open Retained

example : FixedProgressionPelletBoundInput → SmallSlopeMoebiusExpBoundInput :=
  one_implies_five
example : FixedProgressionPelletBoundInput → SmallSlopeLiouvilleExpBoundInput :=
  one_implies_six
example : FixedProgressionPelletBoundInput → RetainedMatrixCellAndNormInput :=
  one_implies_seven
example : CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt :=
  three_tasks_iff
example (h2 : Task02Stmt) (h3 : Task03Stmt) (h5 : Task05Stmt) : AnalyticCoreInputs :=
  glue_analytic_core_of_harvest (three_tasks_iff.mpr ⟨h2,h3,h5⟩)

#print axioms Retained.propagate
#print axioms Retained.extend_char
#print axioms Retained.descend
#print axioms Retained.normalize_slopes
#print axioms Retained.det_coprime
#print axioms Retained.intercept_monic
#print axioms Retained.fixed_normal
#print axioms Retained.primitive_bound
#print axioms Retained.mu_mul
#print axioms Retained.units_expand
#print axioms Retained.Uniform.factor
#print axioms Retained.stripped
#print axioms Retained.one_implies_five
#print axioms Retained.one_implies_six
#print axioms Retained.one_implies_seven
#print axioms Retained.task02_implies_task06
#print axioms Retained.task02_implies_last_three
#print axioms Retained.first_four_iff
#print axioms Retained.three_tasks_iff
