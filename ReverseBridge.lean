module

public import LiftBudget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open Finset FqChar3ExpChowla.Community
open scoped Classical

/-- Lift one Möbius row to Liouville. A small square modulus is handled
by partitioning the entire box, so no inverse of the slope is needed. -/
theorem Corr.lift {w μ v : Poly3 → ℤ} {ε δ B : ℝ} (H : Corr w μ ε δ B)
    (he : 0 < ε) (hd : 0 < δ) (hb : 0 < B)
    (hw : Bounded w) (hμ : IsPolyMuSpec μ) (hv : IsPolyLiouvilleSpec v) :
    Corr w v (ρ ε δ) (ρ ε δ) (enlarge B) := by
  intro N hN M hm a b c d ha hc det da dc ma mc ψ hψ
  let L := N + c.natDegree
  let A := (B+1)*(3:ℝ)^((N:ℝ)*(1-ρ ε δ))
  have expand : (∑ x ∈ M, ψ (x-X^N) * (w (a*x+b):ℂ) * (v (c*x+d):ℂ)) =
      ∑ p ∈ upto L, ∑ x ∈ M, divided a b c d w μ ψ N (p^2) x := by
    rw [sum_comm (s:=upto L)]
    apply sum_congr rfl
    intro x hx
    rw [square_sieve hμ hv (mc x hx).1 (mc x hx).2, mul_sum]
    refine sum_congr rfl ?_
    intro p _
    simp only [divided,mul_ite,mul_zero]
  apply rescale
  rw [expand]
  calc
    _ ≤ ∑ p ∈ upto L, A * decay p.natDegree := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro p hp
      have mp := (mem_upto.mp hp).1
      refine lift_budget hN he hd hb da dc ?_ (divided_trivial hc mp mc hψ hw (mu_bdd hμ))
      intro lt sa sc
      have eq : ((p^2).natDegree:ℝ) = 2*p.natDegree := by
        rw [natDegree_pow,Nat.cast_mul,Nat.cast_ofNat]
      have eq' : (p^2).natDegree = 2*p.natDegree := natDegree_pow _ _
      rw [← eq]
      exact all_residues H hb hm ha hc det ma mc hψ (mp.pow 2)
        (by rwa [eq']) (by rwa [eq,eq']) (by rwa [eq'])
    _ = A * ∑ p ∈ upto L, decay p.natDegree := (mul_sum _ _ _).symm
    _ ≤ A * mass := mul_le_mul_of_nonneg_left (full_mass L) (by unfold A; positivity)
    _ = _ := by unfold A enlarge; ring

theorem five_implies_pure : SmallSlopeMoebiusExpBoundInput → PureLiouville := by
  rintro ⟨ε,δ,B,he,hd,hb,H⟩
  obtain ⟨μ,hμ⟩ := mu_exists
  have C : Corr μ μ ε δ B := by
    intro N hN M hm a b c d ha hc det da dc ma mc ψ hψ
    exact H N hN M hm μ hμ a b c d ha hc det da dc ma mc ψ hψ.1 hψ.2.1 hψ.2.2
  have pos := rho_pos he hd
  have pos' := rho_pos pos pos
  refine ⟨_,_,_,pos',pos',enlarge_pos (enlarge_pos hb),?_⟩
  intro v hv
  have mixed' := C.lift he hd hb (mu_bdd hμ) hμ hv
  exact mixed'.swap.lift pos pos (enlarge_pos hb) (liouville_bdd hv) hμ hv

theorem five_iff_six : SmallSlopeMoebiusExpBoundInput ↔ SmallSlopeLiouvilleExpBoundInput :=
  ⟨fun h => six_iff_pure.mpr (five_implies_pure h),six_implies_five⟩

theorem task06_iff_task07 : Task06Stmt ↔ Task07Stmt :=
  ⟨fun h => ⟨nat_liouville_square_sieve,divisor_sq_series_and_tail_bounds,
      five_iff_six.mp h.2.2⟩,task07_implies_task06⟩

theorem task06_implies_task08 : Task06Stmt → Task08Stmt :=
  fun h => task07_implies_task08 (task06_iff_task07.mp h)

theorem first_five_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ NondegenerateLinWanTorusInput ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput ∧
      SmallSlopeMoebiusExpBoundInput := by
  rw [five_inputs_iff,← six_iff_pure,← five_iff_six]

theorem four_tasks_moebius_iff :
    CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt ∧ Task06Stmt := by
  rw [four_tasks_iff,← task06_iff_task07]

end Retained
