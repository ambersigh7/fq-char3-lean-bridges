module

public import IntegralOrbit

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

theorem centered_strict {x y p : ℤ} (hlo : -p < 2*y) (hhi : 2*y < p)
    (hd : p ∣ x-y) (hne : x ≠ y) : y^2 < x^2 := by
  obtain ⟨k,hk⟩ := hd
  have hn : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
  rcases lt_or_gt_of_ne hn with h|h
  · have e : p*k ≤ p*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have t : 0 < (x-y)*(x+y) := mul_pos_of_neg_of_neg (by omega) (by omega)
    linarith
  · have e : p*1 ≤ p*k := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have t : 0 < (x-y)*(x+y) := mul_pos (by omega) (by omega)
    linarith

theorem centered_unique {ι : Type} {s : Finset ι} (x y : ι → ℤ) (p : ℤ)
    (centered : ∀ i ∈ s, -p < 2*y i ∧ 2*y i < p)
    (modular : ∀ i ∈ s, p ∣ x i-y i)
    (same : ∑ i ∈ s, (y i)^2 = ∑ i ∈ s, (x i)^2) :
    ∀ i ∈ s, y i = x i := by
  have h (i : ι) (hi : i ∈ s) : y i ^ 2 ≤ x i ^ 2 := by
    by_cases e : x i = y i
    · rw [e]
    exact (centered_strict (centered i hi).1 (centered i hi).2 (modular i hi) e).le
  intro i hi
  by_contra ne
  have lt := centered_strict (centered i hi).1 (centered i hi).2 (modular i hi) (Ne.symm ne)
  exact (sum_lt_sum h ⟨i,hi,lt⟩).ne same

theorem integral_second (hc : ringChar K = 3) (hn : ∃ x, ψ x ≠ 1) :
    ∑ k ∈ nz K, (integerSum ψ k)^2 =
      (Fintype.card K:ℤ)^3 - 2*(Fintype.card K:ℤ)^2 - Fintype.card K - 1 := by
  have h := second ψ hn hc
  simp only [integral ψ hc,Complex.norm_intCast,sq_abs] at h
  exact_mod_cast h

/-- Exact lifting needs one modulus only. The raw double sums can be much
larger than the modulus. The moment equality certifies all entries at once. -/
theorem orbit_certificate (hc : ringChar K = 3) (hn : ∃ x, ψ x ≠ 1)
    (y : K → ℤ) (p : ℤ)
    (centered : ∀ k ∈ nz K, -p < 2*y k ∧ 2*y k < p)
    (modular : ∀ k ∈ nz K, p ∣ integerSum ψ k-y k)
    (check : ∑ k ∈ nz K, (y k)^2 =
      (Fintype.card K:ℤ)^3 - 2*(Fintype.card K:ℤ)^2 - Fintype.card K - 1) :
    ∀ k ∈ nz K, T ψ k = (y k:ℂ) := by
  have exact' := centered_unique _ _ _ centered modular (check.trans (integral_second ψ hc hn).symm)
  intro k hk
  rw [integral ψ hc,exact' k hk]

end Orbit
