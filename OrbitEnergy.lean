module

public import OrbitGram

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

theorem squares_invariant (w : K → ℂ) (a : K) {v : K} (hv : v ≠ 0) :
    averageSquares w (a*v^2) = averageSquares w a := by
  unfold averageSquares
  rw [← permute hv (fun u => w (a*u^2))]
  simp only [mul_pow,mul_assoc]

theorem squares_energy (w : K → ℂ) :
    (energy (averageSquares w):ℂ) =
      ((nz K).card:ℂ) * ∑ a ∈ nz K, w a * conj (averageSquares w a) := by
  rw [cast_energy,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ a ∈ nz K, ∑ u ∈ nz K, w (a*u^2)*conj (averageSquares w a) := by
      apply sum_congr rfl
      intro a _
      rw [← sum_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro u hu
      rw [← permute (pow_ne_zero 2 (mem_nz.mp hu)) (fun a => w a * conj (averageSquares w a))]
      apply sum_congr rfl
      intro a _
      rw [mul_comm (u^2),squares_invariant _ _ (mem_nz.mp hu)]

theorem energy_identity (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) :
    ((nz K).card:ℝ) * energy (mix ψ w) =
      ((nz K).card:ℝ) * (Fintype.card K:ℝ)^3 * energy w -
      (Fintype.card K:ℝ)^2 * energy (averageSquares w) -
      ((nz K).card:ℝ) * (Fintype.card K+1:ℝ) * ‖∑ a ∈ nz K, w a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  have norm (z : ℂ) : (‖z‖:ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [expand_energy ψ, sum_congr rfl (fun a ha => roots_row ψ hn w (mem_nz.mp ha)),
    sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_mul,
    squares_energy,cast_energy,norm]
  ring

theorem energy_bound (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) :
    energy (mix ψ w) ≤ (Fintype.card K:ℝ)^3 * energy w := by
  have hnz : 0 < ((nz K).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_nz.mpr one_ne_zero⟩)
  apply le_of_mul_le_mul_left _ hnz
  rw [energy_identity ψ hn,mul_assoc]
  have hE : 0 ≤ energy (averageSquares w) := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : 0 ≤ (Fintype.card K:ℝ)^2 * energy (averageSquares w) := by positivity
  have h₂ : 0 ≤ ((nz K).card:ℝ)*(Fintype.card K+1:ℝ) * ‖∑ a ∈ nz K, w a‖^2 := by positivity
  linarith

theorem energy_exact (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ)
    (hw : ∑ a ∈ nz K, w a = 0) (hz : ∀ a ∈ nz K, averageSquares w a = 0) :
    energy (mix ψ w) = (Fintype.card K:ℝ)^3 * energy w := by
  have nz' : 0 < ((nz K).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_nz.mpr one_ne_zero⟩)
  apply mul_left_cancel₀ nz'.ne'
  have e : energy (averageSquares w) = 0 := sum_eq_zero (fun a ha => by simp [hz a ha])
  rw [energy_identity ψ hn,hw,e,norm_zero]
  ring

end Orbit
