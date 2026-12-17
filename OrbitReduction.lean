module

public import OrbitMoment
public import FqChar3ExpChowla.Interfaces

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

def raw (κ a b : K) := ∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ/(s^2*t)+a*s+b*t)

theorem unfold_T (κ : K) : T ψ κ = raw ψ κ 1 1 := by
  unfold T inner wave raw
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have ns := mem_nz.mp hs
  rw [← permute (pow_ne_zero 2 ns) (fun r =>
    ψ s * ψ (r*(s^2)⁻¹) * ψ (κ*r⁻¹))]
  apply sum_congr rfl
  intro t _
  rw [← ψ.map_add_eq_mul,← ψ.map_add_eq_mul]
  congr 1
  rw [mul_comm (s^2) t,mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 ns),mul_one]
  rw [div_eq_mul_inv,mul_comm t (s^2)]
  ring

theorem normalize {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (κ : K) :
    raw ψ κ a b = T ψ (κ*a^2*b) := by
  rw [unfold_T]
  unfold raw
  rw [← permute ha (fun s => ∑ t ∈ nz K, ψ (κ*a^2*b/(s^2*t)+1*s+1*t))]
  apply sum_congr rfl
  intro s hs
  rw [← permute hb (fun t => ψ (κ*a^2*b/((a*s)^2*t)+1*(a*s)+1*t))]
  apply sum_congr rfl
  intro t ht
  have ns := mem_nz.mp hs
  have nt := mem_nz.mp ht
  simp only [one_mul]
  congr 3
  field_simp

theorem transpose (κ a b : K) :
    (∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ/(s*t^2)+a*s+b*t)) = raw ψ κ b a := by
  rw [sum_comm]
  unfold raw
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro s _
  rw [mul_comm s (t^2)]
  congr 1
  ring

theorem real_value (κ : K) : conj (T ψ κ) = T ψ κ := by
  rw [unfold_T]
  unfold raw
  simp only [map_sum]
  rw [← permute (neg_ne_zero.mpr (one_ne_zero (α:=K)))
    (fun s => ∑ t ∈ nz K, ψ (κ/(s^2*t)+1*s+1*t))]
  apply sum_congr rfl
  intro s _
  rw [← permute (neg_ne_zero.mpr (one_ne_zero (α:=K)))
    (fun t => ψ (κ/(((-1)*s)^2*t)+1*((-1)*s)+1*t))]
  apply sum_congr rfl
  intro t _
  rw [conj_char]
  simp only [neg_one_mul,one_mul,neg_sq,mul_neg,div_neg_eq_neg_div]
  congr 1
  ring

theorem small_field (hn : ∃ x, ψ x ≠ 1) (hchar : ringChar K = 3)
    (hq : Fintype.card K ≤ 18) {κ : K} (hk : κ ≠ 0) :
    ‖T ψ κ‖ ≤ 4*(Fintype.card K:ℝ) := by
  have h := single_le_sum (f:=fun k => ‖T ψ k‖^2) (fun _ _ => sq_nonneg _) (mem_nz.mpr hk)
  rw [second ψ hn hchar] at h
  have hq' : (Fintype.card K:ℝ) ≤ 18 := by exact_mod_cast hq
  have pos := Nat.cast_nonneg (α:=ℝ) (Fintype.card K)
  nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg (Fintype.card K:ℝ))]

def Remaining : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F = 3 →
    18 < Fintype.card F → ∀ χ : AddChar F ℂ, (∃ x, χ x ≠ 1) →
    ∀ κ : F, κ ≠ 0 → ‖T χ κ‖ ≤ 4*(Fintype.card F:ℝ)

theorem reduced_iff : NondegenerateLinWanTorusInput ↔ Remaining := by
  constructor
  · intro h F _ _ _ hc _ χ hn κ hk
    rw [unfold_T]
    exact (h F χ κ 1 1 hc χ.map_zero_eq_one χ.map_add_eq_mul hn hk one_ne_zero one_ne_zero).1
  · intro h F _ _ _ χ κ a b hc h0 hadd hn hk ha hb
    let τ : AddChar F ℂ := ⟨χ,h0,hadd⟩
    have H (k : F) (h' : k ≠ 0) : ‖T τ k‖ ≤ 4*(Fintype.card F:ℝ) := by
      rcases le_or_gt (Fintype.card F) 18 with le|gt
      · exact small_field τ hn hc le h'
      · exact h F hc gt τ hn k h'
    constructor
    · change ‖raw τ κ a b‖ ≤ _
      rw [normalize τ ha hb]
      exact H _ (mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 ha)) hb)
    · change ‖∑ s ∈ nz F, ∑ t ∈ nz F, τ (κ/(s*t^2)+a*s+b*t)‖ ≤ _
      rw [transpose τ,normalize τ hb ha]
      exact H _ (mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 hb)) ha)

end Orbit
