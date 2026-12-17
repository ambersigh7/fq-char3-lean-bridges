module

public import Twisted

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open FqChar3ExpChowla.Community

/-- Only the Liouville–Liouville part of the original small-slope estimate. -/
def PureLiouville : Prop :=
  ∃ ε δ B : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < B ∧
    ∀ v : Poly3 → ℤ, IsPolyLiouvilleSpec v → Corr v v ε δ B

theorem mixed {ε δ B : ℝ} {μ v : Poly3 → ℤ}
    (H : Corr v v ε δ B) (hB : 0 < B) (hv : IsPolyLiouvilleSpec v) (hμ : IsPolyMuSpec μ) :
    Corr μ v (trim ε δ) (δ/16) (enlarge B) :=
  (H.sieve hB (liouville_bdd hv) hv hμ).swap

theorem six_iff_pure : SmallSlopeLiouvilleExpBoundInput ↔ PureLiouville := by
  constructor
  · rintro ⟨ε,δ,B,hε,hδ,hB,H⟩
    obtain ⟨μ,hμ⟩ := mu_exists
    refine ⟨ε,δ,B,hε,hδ,hB,?_⟩
    intro v hv N hN M hm a b c d ha hc det da dc ma mc ψ hψ
    exact (H N hN M hm μ v hμ hv a b c d ha hc det da dc ma mc ψ hψ.1 hψ.2.1 hψ.2.2).1
  · rintro ⟨ε,δ,B,hε,hδ,hB,H⟩
    refine ⟨trim ε δ,δ/16,max B (enlarge B),trim_pos hε hδ,by positivity,
      lt_of_lt_of_le hB (le_max_left _ _),?_⟩
    intro N hN M hm μ v hμ hv a b c d ha hc det da dc ma mc ψ h0 hadd hnorm
    have hvv : Corr v v (trim ε δ) (δ/16) (max B (enlarge B)) :=
      (H v hv).weaken hB (min_le_left _ _) (by linarith) (le_max_left _ _)
    have hmv : Corr μ v (trim ε δ) (δ/16) (max B (enlarge B)) :=
      (mixed (H v hv) hB hv hμ).weaken (enlarge_pos hB) le_rfl le_rfl (le_max_right _ _)
    exact ⟨hvv N hN M hm a b c d ha hc det da dc ma mc ψ ⟨h0,hadd,hnorm⟩,
      hmv N hN M hm a b c d ha hc det da dc ma mc ψ ⟨h0,hadd,hnorm⟩⟩

theorem six_implies_five : SmallSlopeLiouvilleExpBoundInput → SmallSlopeMoebiusExpBoundInput := by
  rintro ⟨ε,δ,B,hε,hδ,hB,H⟩
  obtain ⟨v,hv⟩ := liouville_exists
  refine ⟨trim ε δ,δ/16,enlarge B,trim_pos hε hδ,by positivity,enlarge_pos hB,?_⟩
  intro N hN M hm μ hμ a b c d ha hc det da dc ma mc ψ h0 hadd hnorm
  have hmv : Corr μ v ε δ B := by
    intro n hn S hs r s t u hr ht hdet dr dt mr mt χ hχ
    exact (H n hn S hs μ v hμ hv r s t u hr ht hdet dr dt mr mt χ hχ.1 hχ.2.1 hχ.2.2).2
  exact hmv.sieve hB (mu_bdd hμ) hv hμ N hN M hm a b c d ha hc det da dc ma mc
    ψ ⟨h0,hadd,hnorm⟩

theorem task07_implies_task06 (h : Task07Stmt) : Task06Stmt :=
  ⟨euclidean_shift_linear_forms,nat_moebius_gcd_stripping,six_implies_five h.2.2⟩

theorem four_tasks_iff :
    CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt ∧ Task07Stmt := by
  rw [five_tasks_iff]
  exact ⟨fun ⟨a,b,c,_,e⟩ => ⟨a,b,c,e⟩,fun ⟨a,b,c,e⟩ => ⟨a,b,c,task07_implies_task06 e,e⟩⟩

theorem five_inputs_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ NondegenerateLinWanTorusInput ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput ∧ PureLiouville := by
  rw [six_inputs_iff, ← six_iff_pure]
  exact ⟨fun ⟨a,b,c,d,_,f⟩ => ⟨a,b,c,d,f⟩,
    fun ⟨a,b,c,d,f⟩ => ⟨a,b,c,d,six_implies_five f,f⟩⟩

end Retained
