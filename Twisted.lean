module

public import CountSquares

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open scoped Classical
open Finset UniqueFactorizationMonoid

def Corr (u v : Poly3 → ℤ) (ε δ B : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ M : Finset Poly3, IsMonicDegFinset M N →
    ∀ a b c d : Poly3, a ≠ 0 → c ≠ 0 → a*d-c*b ≠ 0 →
    (a.natDegree : ℝ) ≤ ε*N → (c.natDegree : ℝ) ≤ ε*N →
    (∀ x ∈ M, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree) →
    (∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree) →
    ∀ χ : Poly3 → ℂ, IsUnitaryAddChar χ →
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ M,
      χ (x-X^N) * (u (a*x+b) : ℂ) * (v (c*x+d) : ℂ)‖ ≤ B * (3 : ℝ)^(-(δ*N))

def Bounded (u : Poly3 → ℤ) : Prop := ∀ y, ‖(u y : ℂ)‖ ≤ 1

theorem liouville_exists : ∃ v : Poly3 → ℤ, IsPolyLiouvilleSpec v := by
  refine ⟨fun f => if f = 0 then 0 else (-1 : ℤ)^(normalizedFactors f).card,?_⟩
  intro f
  exact ⟨fun e => by simp [e],fun e => by simp [e]⟩

theorem liouville_bdd {v : Poly3 → ℤ} (hv : IsPolyLiouvilleSpec v) : Bounded v := by
  intro y
  by_cases hy : y = 0
  · simp [(hv y).1 hy]
  · simp [(hv y).2 hy]

theorem mu_as_filter {v μ : Poly3 → ℤ} (hv : IsPolyLiouvilleSpec v) (hμ : IsPolyMuSpec μ)
    (y : Poly3) : (μ y : ℂ) = (if Squarefree y then (1:ℂ) else 0) * (v y : ℂ) := by
  by_cases hy : y = 0
  · simp only [(hμ y).1 hy,(hv y).1 hy, Int.cast_zero,mul_zero]
  split
  · next h => rw [one_mul, (hμ y).2 hy |>.1 h, (hv y).2 hy]
  · next h => rw [zero_mul, (hμ y).2 hy |>.2 h, Int.cast_zero]

theorem mu_bdd {μ : Poly3 → ℤ} (hμ : IsPolyMuSpec μ) : Bounded μ := by
  obtain ⟨v,hv⟩ := liouville_exists
  intro y
  rw [mu_as_filter hv hμ]
  split
  · rw [one_mul]; exact liouville_bdd hv y
  · simp

theorem rescale {N : ℕ} {Z : ℂ} {B δ : ℝ}
    (hb : ‖Z‖ ≤ B * (3 : ℝ)^((N : ℝ)*(1-δ))) :
    ‖((3 : ℂ)^N)⁻¹ * Z‖ ≤ B * (3 : ℝ)^(-(δ*N)) := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
  refine hb.trans_eq ?_
  rw [show (N : ℝ)*(1-δ) = N + -(δ*N) by ring, Real.rpow_add (by norm_num : (0:ℝ) < 3),
    Real.rpow_natCast]
  ring

theorem Corr.swap {u v : Poly3 → ℤ} {ε δ B : ℝ} (H : Corr u v ε δ B) :
    Corr v u ε δ B := by
  intro N hN M hm a b c d ha hc det da dc ma mc ψ hψ
  have hdet : c*b-a*d ≠ 0 := fun e => det (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  refine le_trans (le_of_eq ?_) (H N hN M hm c d a b hc ha hdet dc da mc ma ψ hψ)
  congr 2
  refine sum_congr rfl ?_
  intro x _
  ring

def trim (ε δ : ℝ) := min ε (δ/16)
def enlarge (B : ℝ) := (B+1)*mass

theorem trim_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : 0 < trim ε δ :=
  lt_min hε (by positivity)

theorem enlarge_pos {B : ℝ} (hB : 0 < B) : 0 < enlarge B :=
  mul_pos (by positivity) mass_pos

theorem Corr.sieve {u v μ : Poly3 → ℤ} {ε δ B : ℝ} (H : Corr u v ε δ B)
    (hB : 0 < B) (hu : Bounded u) (hv : IsPolyLiouvilleSpec v) (hμ : IsPolyMuSpec μ) :
    Corr u μ (trim ε δ) (δ/16) (enlarge B) := by
  intro N hN M hm a b c d ha hc det da dc ma mc ψ hψ
  have d₁ := da.trans (mul_le_mul_of_nonneg_right (min_le_left ε (δ/16)) (Nat.cast_nonneg N))
  have d₂ := dc.trans (mul_le_mul_of_nonneg_right (min_le_left ε (δ/16)) (Nat.cast_nonneg N))
  have d₃ := dc.trans (mul_le_mul_of_nonneg_right (min_le_right ε (δ/16)) (Nat.cast_nonneg N))
  let w (x : Poly3) := (u (a*x+b) : ℂ) * (v (c*x+d) : ℂ)
  have hw : ∀ x ∈ M, ‖w x‖ ≤ 1 := by
    intro x _
    rw [show w x = (u (a*x+b):ℂ) * (v (c*x+d):ℂ) from rfl,norm_mul]
    exact (mul_le_mul (hu _) (liouville_bdd hv _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hb (χ : Poly3 → ℂ) (hχ : IsUnitaryAddChar χ) :
      ‖∑ x ∈ M, χ (x-X^N)*w x‖ ≤ B * (3:ℝ)^((N:ℝ)*(1-δ)) := by
    simp only [w,← mul_assoc]
    exact unscale (H N hN M hm a b c d ha hc det d₁ d₂ ma mc χ hχ)
  apply rescale
  refine le_trans (le_of_eq ?_) (restrict_squarefree hc hB d₃ mc hψ hw hb)
  congr 1
  refine sum_congr rfl ?_
  intro x _
  rw [mu_as_filter hv hμ]
  unfold w
  ring

theorem Corr.weaken {u v : Poly3 → ℤ} {ε δ B ε' δ' B' : ℝ} (H : Corr u v ε δ B)
    (hB : 0 < B) (he : ε' ≤ ε) (hd : δ' ≤ δ) (hb : B ≤ B') :
    Corr u v ε' δ' B' := by
  intro N hN M hm a b c d ha hc det da dc ma mc ψ hψ
  have ht := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N)
  refine (H N hN M hm a b c d ha hc det (da.trans ht) (dc.trans ht) ma mc ψ hψ).trans ?_
  exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)))) (by positivity) (hB.le.trans hb)

end Retained
