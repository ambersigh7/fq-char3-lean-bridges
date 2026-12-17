import ReverseBridge

open FqChar3ExpChowla
open FqChar3ExpChowla.Community
open Retained

example : SmallSlopeMoebiusExpBoundInput ↔ SmallSlopeLiouvilleExpBoundInput := five_iff_six
example : Task06Stmt ↔ Task07Stmt := task06_iff_task07
example : SmallSlopeMoebiusExpBoundInput → RetainedMatrixCellAndNormInput :=
  fun H => six_implies_seven (five_iff_six.mp H)
example : Task06Stmt → Task08Stmt := task06_implies_task08

#print axioms Retained.square_core
#print axioms Retained.maximal_sq
#print axioms Retained.core_eq
#print axioms Retained.sign_strip
#print axioms Retained.square_sieve
#print axioms Retained.split_box
#print axioms Retained.single_residue
#print axioms Retained.all_residues
#print axioms Retained.full_mass
#print axioms Retained.lift_budget
#print axioms Retained.Corr.lift
#print axioms Retained.five_implies_pure
#print axioms Retained.five_iff_six
#print axioms Retained.task06_iff_task07
#print axioms Retained.task06_implies_task08
#print axioms Retained.first_five_iff
#print axioms Retained.four_tasks_moebius_iff
