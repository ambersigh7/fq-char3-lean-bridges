module

public import LayerEstimate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open Finset
open scoped Classical

def saving (δ : ℝ) := min (1/4) (δ/8)

theorem layer_budget {B δ Y : ℝ} {n i : ℕ} (hn : 1 ≤ n)
    (hb : 0 < B) (hd : 0 < δ)
    (large : Y ≤ (3:ℝ)^((n:ℝ)-i))
    (small : i < n → Y ≤ B*(3:ℝ)^(2*(i:ℝ)+((n:ℝ)-i)*(1-δ))) :
    Y ≤ (B+1)*(3:ℝ)^((n:ℝ)*(1-saving δ)) := by
  have np : (0:ℝ) < n := by positivity
  by_cases h : (i:ℝ) ≤ saving δ*n
  · have a := mul_le_mul_of_nonneg_right
      (show saving δ ≤ 1/4 from min_le_left _ _) np.le
    have b := mul_le_mul_of_nonneg_right
      (show saving δ ≤ δ/8 from min_le_right _ _) np.le
    have lt : i < n := by exact_mod_cast (show (i:ℝ) < n by linarith)
    have loss := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ n/4 by linarith) hd.le
    refine (small lt).trans (mul_le_mul (by linarith : B ≤ B+1) ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · refine large.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      ?_).trans (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ B+1)))
    linarith

theorem shift_degree {n : ℕ} {h : Poly3} {σ : ZMod 3}
    (hz : ∀ f ∈ boxSet n, C σ*f+h ∈ boxSet n) : h.natDegree ≤ n := by
  have e := ((box_spec n _).mp (hz _ ((box_spec n _).mpr (center_mem n)))).2
  have h₁ := natDegree_C_mul_le σ (X^n)
  rw [natDegree_X_pow] at h₁
  have h₂ := natDegree_sub_le (C σ*X^n+h) (C σ*X^n)
  rw [add_sub_cancel_left,e,max_eq_left h₁] at h₂
  exact h₂

/-- Remove the coprimality weight by exact gcd partition and a uniform
subexponential bound for the squarefree divisor count of the shift. -/
theorem remove_coprime {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ) (H : CoprimeEstimate B δ) :
    Untrimmed := by
  have hs : 0 < saving δ := lt_min (by norm_num) (by positivity)
  have hs' : 0 < saving δ/2 := by positivity
  obtain ⟨K,hK,count⟩ := sf_subexp hs'
  refine ⟨K*(B+1),saving δ/2,by positivity,hs',?_⟩
  intro n hn M hm μ hμ σ h hσ hh hz ψ hp
  have eq : M = boxSet n := by ext f; rw [hm f,box_spec n f]
  subst M
  have ct := count h n hh (shift_degree hz)
  apply rescale
  have zero : ∀ f, ¬ Squarefree f → term n μ (C σ) h ψ f = 0 := by
    intro f bad
    have e : μ f = 0 := by
      by_cases nf : f = 0
      · exact (hμ f).1 nf
      · exact (hμ f).2 nf |>.2 bad
    simp [term,e]
  change ‖∑ f ∈ boxSet n, term n μ (C σ) h ψ f‖ ≤ _
  rw [partition n h _ zero]
  let Z := (B+1)*(3:ℝ)^((n:ℝ)*(1-saving δ))
  have each (g : Poly3) (m : g ∈ divisorsSF h n) : ‖block n μ (C σ) h ψ g‖ ≤ Z := by
    obtain ⟨hu,dv,_⟩ := mem_filter.mp m
    obtain ⟨hg,le⟩ := mem_upto.mp hu
    exact layer_budget hn hb hd (block_naive hμ hp le) (block_estimate H hb hμ hσ hh hz hp hg dv)
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ct (by unfold Z; positivity : 0 ≤ Z)).trans_eq ?_
  unfold Z
  rw [mul_mul_mul_comm K _ (B+1) _,← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  ring_nf

/-- Paper Corollary 4.1, conditional only on upstream input 3. -/
theorem untrimmed_from_three (h : Macroscopic18deBilinearBoundInput) : Untrimmed := by
  obtain ⟨_,_,hb,hd,H⟩ := macro_zero h
  exact remove_coprime hb hd H

theorem untrimmed_from_either :
    FixedProgressionPelletBoundInput ∨ Macroscopic18deBilinearBoundInput → Untrimmed :=
  Or.rec untrimmed_from_one untrimmed_from_three

end Retained
