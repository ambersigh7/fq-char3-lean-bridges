module

public import OrbitReduction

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

/-- A sign-pair representative chosen independently of the character values. -/
def half (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  (nz K).filter (fun x => Fintype.equivFin K x < Fintype.equivFin K (-x))

omit [Fintype K] [DecidableEq K] in
theorem not_fixed (hc : ringChar K = 3) {x : K} (hx : x ≠ 0) : x ≠ -x := by
  have h := three_eq_zero_of_ringChar_three hc
  intro he
  apply hx
  linear_combination x*h - he

theorem sign_pair {R : Type} [Field R] (hc : ringChar K = 3) (F : K → R) :
    ∑ s ∈ nz K, F s = ∑ s ∈ half K, (F s+F (-s)) := by
  let P (s : K) := Fintype.equivFin K s < Fintype.equivFin K (-s)
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (nz K) P F]
  congr 1
  symm
  refine sum_bij (fun s _ => -s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    obtain ⟨hs',hl⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_nz.mpr (neg_ne_zero.mpr (mem_nz.mp hs')),by
      unfold P; rw [neg_neg]; exact not_lt.mpr hl.le⟩
  · intro s _ t _ e
    exact neg_injective e
  · intro t ht
    obtain ⟨ht',hl⟩ := mem_filter.mp ht
    have nt := mem_nz.mp ht'
    have ne := (Fintype.equivFin K).injective.ne (not_fixed hc nt)
    refine ⟨-t, mem_filter.mpr ⟨mem_nz.mpr (neg_ne_zero.mpr nt),?_⟩,neg_neg t⟩
    rw [neg_neg]
    exact lt_of_le_of_ne (not_lt.mp hl) ne.symm

def phase (κ s t : K) := κ/(s^2*t)+s+t

omit [Fintype K] [DecidableEq K] in
theorem flip (κ s t : K) : phase κ (-s) (-t) = -phase κ s t := by
  simp only [phase,neg_sq,mul_neg,div_neg_eq_neg_div]
  ring

open scoped Classical

def integerSum (κ : K) : ℤ :=
  ∑ s ∈ half K, ∑ t ∈ nz K, if ψ (phase κ s t) = 1 then 2 else -1

omit [Fintype K] [DecidableEq K] in
theorem pair_eval {R : Type} [Field R] (hc : ringChar K = 3) (χ : AddChar K R)
    (ker : ∀ x, χ x = 1 ↔ ψ x = 1) (x : K) :
    χ x + χ (-x) = ((if ψ x = 1 then (2:ℤ) else -1):ℤ) := by
  have h := three_eq_zero_of_ringChar_three hc
  have he : -x = x+x := by linear_combination -x*h
  rw [he,χ.map_add_eq_mul]
  split
  · next hv => rw [(ker x).mpr hv]; norm_num
  · next hv =>
      have ne : χ x - 1 ≠ 0 := sub_ne_zero.mpr (mt (ker x).mp hv)
      have cube : χ x * χ x * χ x = 1 := by
        rw [← χ.map_add_eq_mul,← χ.map_add_eq_mul,← he,neg_add_cancel,χ.map_zero_eq_one]
      push_cast
      apply mul_left_cancel₀ ne
      linear_combination cube

/-- The complex sum and any finite-field realization with the same character
kernel come from one integer. -/
theorem common_lift {R : Type} [Field R] (hc : ringChar K = 3) (χ : AddChar K R)
    (ker : ∀ x, χ x = 1 ↔ ψ x = 1) (κ : K) :
    (∑ s ∈ nz K, ∑ t ∈ nz K, χ (phase κ s t)) = (integerSum ψ κ : R) := by
  rw [sign_pair hc,integerSum,Int.cast_sum]
  apply sum_congr rfl
  intro s _
  have neg : (∑ t ∈ nz K, χ (phase κ (-s) t)) =
      ∑ t ∈ nz K, χ (phase κ (-s) (-t)) := by
    symm
    apply sum_bij (fun t _ => -t)
    · intro t ht; exact mem_nz.mpr (neg_ne_zero.mpr (mem_nz.mp ht))
    · intro t _ u _ e; exact neg_injective e
    · intro u hu; exact ⟨-u,mem_nz.mpr (neg_ne_zero.mpr (mem_nz.mp hu)),neg_neg u⟩
    · intro t _; rfl
  rw [neg,← sum_add_distrib,Int.cast_sum]
  apply sum_congr rfl
  intro t _
  rw [flip]
  exact pair_eval ψ hc χ ker _

theorem integral (hc : ringChar K = 3) (κ : K) :
    T ψ κ = (integerSum ψ κ : ℂ) := by
  rw [unfold_T,raw]
  simp only [one_mul]
  exact common_lift ψ hc ψ (fun _ => Iff.rfl) κ

end Orbit
