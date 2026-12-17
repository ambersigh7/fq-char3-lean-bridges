import SieveBridge

open FqChar3ExpChowla
open FqChar3ExpChowla.Community
open Retained

example : SmallSlopeLiouvilleExpBoundInput → SmallSlopeMoebiusExpBoundInput :=
  six_implies_five
example : Task07Stmt → Task06Stmt := task07_implies_task06
example : PureLiouville → SmallSlopeMoebiusExpBoundInput ∧
    SmallSlopeLiouvilleExpBoundInput ∧ RetainedMatrixCellAndNormInput :=
  fun H => let h := six_iff_pure.mpr H
           ⟨six_implies_five h, h, six_implies_seven h⟩

#print axioms Retained.project
#print axioms Retained.square_filter
#print axioms Retained.total_decay
#print axioms Retained.count_divisible
#print axioms Retained.restrict_squarefree
#print axioms Retained.Corr.sieve
#print axioms Retained.six_iff_pure
#print axioms Retained.six_implies_five
#print axioms Retained.task07_implies_task06
#print axioms Retained.four_tasks_iff
#print axioms Retained.five_inputs_iff
