module

public import SquareFilter
public import Projection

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

def ratio : ℝ := (3 : ℝ)^(-(1:ℝ)/2)
def mass : ℝ := (1-ratio)⁻¹

theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem mass_pos : 0 < mass := inv_pos.mpr (sub_pos.mpr ratio_lt)

theorem geom (m : ℕ) : ∑ i ∈ range m, ratio^i ≤ mass := by
  rw [geom_sum_eq ratio_lt.ne, mass, div_le_iff_of_neg (sub_neg.mpr ratio_lt)]
  have h : ratio - 1 = -(1-ratio) := by ring
  rw [h, mul_neg, inv_mul_cancel₀ (sub_pos.mpr ratio_lt).ne']
  have : 0 ≤ ratio ^ m := pow_nonneg (by unfold ratio; positivity) _
  linarith

def decay (m : ℕ) := (3:ℝ)^(-(3/2:ℝ)*m)

theorem decay_pos (m : ℕ) : 0 < decay m := by unfold decay; positivity

theorem pay_degree (m : ℕ) : (3:ℝ)^m * decay m = ratio ^ m := by
  unfold decay ratio
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 3),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  ring

/-- An absolutely summable majorant over arbitrary finite sets of normalized primes. -/
theorem total_decay {P : Finset Poly3} (hP : PrimeSet P) :
    ∑ S ∈ P.powerset, decay (bundle S).natDegree ≤ mass := by
  let deg (S : Finset Poly3) := (bundle S).natDegree
  let m := P.powerset.sup deg + 1
  have maps : ∀ S ∈ P.powerset, deg S ∈ range m := fun S h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=deg) h))
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum ?_).trans (geom m)
  intro i _
  let T := P.powerset.filter (fun S => deg S = i)
  have hh (S : Finset Poly3) (h : S ∈ T) : PrimeSet S ∧ (bundle S).natDegree = i := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨hP.mono (mem_powerset.mp h1),h2⟩
  have hc : T.card ≤ 3^i := by
    rw [← box_card]
    refine card_le_card_of_injOn bundle ?_ ?_
    · intro S hS
      exact (box_spec i _).mpr ⟨(hh S hS).1.monic,(hh S hS).2⟩
    · intro S hS U hU eq
      have factors := congrArg UniqueFactorizationMonoid.normalizedFactors eq
      rw [(hh S hS).1.recover,(hh U hU).1.recover] at factors
      exact Finset.val_injective factors
  calc
    _ = ∑ _ ∈ T, decay i := sum_congr rfl (fun S h => congrArg decay (hh S h).2)
    _ = (T.card:ℝ)*decay i := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3:ℝ)^i * decay i := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (decay_pos i).le
    _ = _ := pay_degree i

/-- Interpolate the uniform twist estimate with the bound from counting quotients. -/
theorem interpolate {B δ Y : ℝ} {N e m : ℕ} (hB : 0 < B)
    (he : (e:ℝ) ≤ δ/16*N)
    (analytic : Y ≤ B * (3:ℝ)^((N:ℝ)*(1-δ)))
    (trivial : Y ≤ (3:ℝ)^((N:ℝ)+e-2*m)) :
    Y ≤ ((B+1) * (3:ℝ)^((N:ℝ)*(1-δ/16))) * decay m := by
  unfold decay
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  by_cases h : (m:ℝ) ≤ δ/4*N
  · refine analytic.trans (mul_le_mul (by linarith : B ≤ B+1) ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  · refine trivial.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      ?_).trans (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ B+1)))
    linarith

end Retained
