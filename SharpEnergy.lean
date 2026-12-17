module

public import OrbitEnergy

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Finset FqChar3ExpChowla
open scoped ComplexConjugate
noncomputable section
namespace Orbit
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable (ψ : AddChar K ℂ)

theorem exists_square_move (hc : ringChar K = 3) (size : 3 < Fintype.card K) :
    ∃ v : K, v ≠ 0 ∧ v^2 ≠ 1 := by
  by_contra! h
  have eq : roots (1:K) = nz K := by
    ext v
    rw [roots,mem_filter]
    exact ⟨And.left,fun hv => ⟨hv,h v (mem_nz.mp hv)⟩⟩
  have e := two_roots hc
  have f : nz K = univ.erase 0 := by ext; simp
  rw [eq,f,card_erase_of_mem (mem_univ 0),card_univ] at e
  omega

/-- Equality is attained on a difference of translates inside one square class. -/
theorem sharp (hn : ∃ x, ψ x ≠ 1) (hc : ringChar K = 3) (size : 3 < Fintype.card K) :
    ∃ w : K → ℂ, 0 < energy w ∧
      energy (mix ψ w) = (Fintype.card K:ℝ)^3 * energy w := by
  obtain ⟨v,hv,ne⟩ := exists_square_move hc size
  let d (a : K) : ℂ := if a=1 then 1 else 0
  let w (a : K) := d a - d (v^2*a)
  have ew : w 1 = 1 := by simp [w,d,ne]
  refine ⟨w,?_,energy_exact ψ hn w ?_ ?_⟩
  · have h := single_le_sum (f:=fun a => ‖w a‖^2) (fun _ _ => sq_nonneg _)
      (mem_nz.mpr (one_ne_zero (α:=K)))
    rw [ew,norm_one,one_pow] at h
    exact lt_of_lt_of_le zero_lt_one h
  · unfold w
    rw [sum_sub_distrib,permute (pow_ne_zero 2 hv) d,sub_self]
  · intro a _
    unfold averageSquares w
    rw [sum_sub_distrib]
    simp_rw [← mul_assoc (v^2) a,mul_comm (v^2) a]
    exact sub_eq_zero.mpr (squares_invariant d a hv).symm

open scoped Classical in
/-- A single second moment localizes possible failures of the 4q threshold. -/
theorem exceptional (hn : ∃ x, ψ x ≠ 1) (hc : ringChar K = 3) :
    16 * ((nz K).filter (fun k => 4*(Fintype.card K:ℝ) < ‖T ψ k‖)).card <
      Fintype.card K := by
  let q := Fintype.card K
  let S := (nz K).filter (fun k => 4*(q:ℝ) < ‖T ψ k‖)
  have h : (S.card:ℝ)*(4*(q:ℝ))^2 ≤ ∑ x ∈ nz K, ‖T ψ x‖^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=S) (g:=fun x => ‖T ψ x‖^2) ?_).trans ?_
    · intro k hk
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2.le _
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [second ψ hn hc] at h
  have pos : (0:ℝ) < q := by unfold q; positivity
  have hs : 16*(S.card:ℝ) < q := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (q:ℝ))
    unfold q at *
    linarith [sq_nonneg (Fintype.card K:ℝ)]
  change 16*S.card < q
  exact_mod_cast hs

end Orbit
