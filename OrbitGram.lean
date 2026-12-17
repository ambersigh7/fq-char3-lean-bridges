module

public import LiftCertificate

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

def energy (w : K → ℂ) := ∑ x ∈ nz K, ‖w x‖^2

def mix (w : K → ℂ) (k : K) := ∑ a ∈ nz K, w a * T ψ (a*k)

def averageSquares (w : K → ℂ) (a : K) := ∑ u ∈ nz K, w (a*u^2)

theorem cast_energy (w : K → ℂ) :
    (energy w:ℂ) = ∑ x ∈ nz K, w x * conj (w x) := by
  simp only [energy,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram (hn : ∃ x, ψ x ≠ 1) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ k ∈ nz K, T ψ (a*k) * conj (T ψ (b*k))) =
      (Fintype.card K:ℂ)^2 *
        ((if b=a then (Fintype.card K:ℂ) else 0) - (roots (b/a)).card) -
          Fintype.card K - 1 := by
  have h := autocorrelation ψ hn (div_ne_zero hb ha)
  rw [ac,← permute ha] at h
  simpa only [← mul_assoc,div_mul_cancel₀ _ ha,div_eq_one_iff_eq ha] using h

theorem expand_energy (w : K → ℂ) :
    (energy (mix ψ w):ℂ) = ∑ a ∈ nz K, ∑ b ∈ nz K, w a * conj (w b) *
      ∑ k ∈ nz K, T ψ (a*k) * conj (T ψ (b*k)) := by
  rw [cast_energy]
  unfold mix
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  refine sum_congr rfl ?_
  intro k _
  rw [map_mul (starRingEnd ℂ)]
  ring

theorem weighted_roots (v : K → ℂ) {a : K} (ha : a ≠ 0) :
    (∑ b ∈ nz K, v b * (roots (b/a)).card) = averageSquares v a := by
  have e (b : K) :
      v b * (roots (b/a)).card = ∑ u ∈ nz K, if u^2 = b/a then v b else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [e]
  rw [sum_comm,averageSquares]
  refine sum_congr rfl ?_
  intro u hu
  have nz' := mul_ne_zero ha (pow_ne_zero 2 (mem_nz.mp hu))
  rw [sum_eq_single_of_mem _ (mem_nz.mpr nz')]
  · rw [ite_eq_left (by field_simp)]
  · intro b _ ne
    apply ite_eq_right
    intro h
    exact ne (by rw [h];field_simp)

theorem roots_row (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) {a : K} (ha : a ≠ 0) :
    (∑ b ∈ nz K, w a * conj (w b) * ∑ k ∈ nz K, T ψ (a*k) * conj (T ψ (b*k))) =
      (Fintype.card K:ℂ)^3 * (w a*conj (w a)) -
      (Fintype.card K:ℂ)^2 * (w a*conj (averageSquares w a)) -
      (Fintype.card K+1:ℂ) * (w a * conj (∑ b ∈ nz K, w b)) := by
  let q : ℂ := Fintype.card K
  have row (b : K) (hb : b ∈ nz K) :
      w a * conj (w b) * (∑ k ∈ nz K, T ψ (a*k) * conj (T ψ (b*k))) =
        (if b=a then q^3*(w a*conj (w a)) else 0) -
        q^2*(w a*(conj (w b)*(roots (b/a)).card)) -
        (q+1)*(w a*conj (w b)) := by
    rw [gram ψ hn ha (mem_nz.mp hb)]
    unfold q
    split
    · next he => subst b; ring
    · ring
  rw [sum_congr rfl row,sum_sub_distrib,sum_sub_distrib,sum_ite_eq' (nz K) a,
    ite_eq_left (mem_nz.mpr ha),← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  rw [weighted_roots (fun b => conj (w b)) ha]
  simp only [q,averageSquares,map_sum]

end Orbit
