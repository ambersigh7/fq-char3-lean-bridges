import RetainedBridge

open FqChar3ExpChowla
open FqChar3ExpChowla.Community
open Retained

example : SmallSlopeLiouvilleExpBoundInput → RetainedMatrixCellAndNormInput :=
  six_implies_seven
example : Task07Stmt → Task08Stmt := task07_implies_task08

#print axioms Retained.chart_exists
#print axioms Retained.neighbor_card
#print axioms Retained.matrix
#print axioms Retained.six_implies_seven
#print axioms Retained.task07_implies_task08
#print axioms Retained.five_tasks_iff
#print axioms Retained.six_inputs_iff
