module

public import Fixed

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open Finset UniqueFactorizationMonoid
open scoped Classical

theorem mu_mul {μ : Poly3 → ℤ} (hμ : IsPolyMuSpec μ) (g y : Poly3) :
    (μ (g*y):ℂ) = if IsCoprime g y then (μ g:ℂ)*(μ y:ℂ) else 0 := by
  by_cases hg : g = 0
  · simp [hg,(hμ 0).1 rfl]
  by_cases hy : y = 0
  · simp [hy,(hμ 0).1 rfl]
  have hgy := mul_ne_zero hg hy
  by_cases fs : Squarefree (g*y)
  · obtain ⟨cp,fg,fy⟩ := squarefree_mul_iff.mp fs
    rw [ite_eq_left cp.isCoprime,(hμ _).2 hgy |>.1 fs,(hμ _).2 hg |>.1 fg,
      (hμ _).2 hy |>.1 fy,normalizedFactors_mul hg hy,Multiset.card_add,pow_add,Int.cast_mul]
  · rw [(hμ _).2 hgy |>.2 fs,Int.cast_zero]
    split
    · next h =>
        by_cases fg : Squarefree g
        · have fy : ¬ Squarefree y := fun h' => fs (squarefree_mul_iff.mpr ⟨h.isRelPrime,fg,h'⟩)
          rw [(hμ y).2 hy |>.2 fy,Int.cast_zero,mul_zero]
        · rw [(hμ g).2 hg |>.2 fg,Int.cast_zero,zero_mul]
    · rfl

def unitsMod (g : Poly3) := (remainders g.natDegree).filter (IsCoprime g)

theorem rem_iff {g y r : Poly3} (hg : g.Monic) (hr : r ∈ remainders g.natDegree) :
    g ∣ y-r ↔ y %ₘ g = r := by
  have hd : r.degree < g.degree := by rw [degree_eq_natDegree hg.ne_zero]; exact mem_rem.mp hr
  constructor
  · intro h
    rw [modByMonic_eq_of_dvd_sub hg h,modByMonic_eq_self_iff hg |>.mpr hd]
  · intro e
    rw [← e]
    exact (dvd_sub_comm.mp (dvd_modByMonic_sub y g))

theorem rem_coprime (g : Poly3) (y : Poly3) :
    IsCoprime g (y %ₘ g) ↔ IsCoprime g y := by
  constructor
  · intro h
    have e := h.add_mul_left_right (y /ₘ g)
    rwa [modByMonic_add_div] at e
  · intro h
    have e := h.add_mul_left_right (-(y /ₘ g))
    rw [mul_neg,← sub_eq_add_neg,← modByMonic_eq_sub_mul_div] at e
    exact e

theorem units_expand {μ : Poly3 → ℤ} {g : Poly3} (hμ : IsPolyMuSpec μ) (hg : g.Monic)
    (y : Poly3) :
    (μ (g*y):ℂ) = ∑ r ∈ unitsMod g, if g ∣ y-r then (μ g:ℂ)*(μ y:ℂ) else 0 := by
  have hr : y %ₘ g ∈ remainders g.natDegree := by
    rw [mem_rem,← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  rw [mu_mul hμ]
  split
  · next h =>
      have mem : y %ₘ g ∈ unitsMod g := mem_filter.mpr ⟨hr,(rem_coprime g y).mpr h⟩
      rw [sum_eq_single_of_mem _ mem,ite_eq_left ((rem_iff hg hr).mpr rfl)]
      intro r h' ne
      exact ite_eq_right (mt (rem_iff hg (mem_filter.mp h').1).mp (Ne.symm ne))
  · next h =>
      symm
      refine sum_eq_zero ?_
      intro r h'
      obtain ⟨hr',cp⟩ := mem_filter.mp h'
      apply ite_eq_right
      intro dvd
      apply h
      rw [← rem_coprime g y,(rem_iff hg hr').mp dvd]
      exact cp

/-- Static common factors can be put back after projection onto good residues.
The argument charges at most the full modulus size. -/
theorem Uniform.factor {μ : Poly3 → ℤ} {g a b c d base : Poly3} {S : Finset Poly3}
    {B : ℝ} (hμ : IsPolyMuSpec μ) (hg : g.Monic) (hb : 0 ≤ B)
    (H : Uniform S base (μpair μ a b c d) B) :
    Uniform S base (μpair μ (g*a) (g*b) c d) ((3:ℝ)^g.natDegree*B) := by
  intro ψ hψ
  have e : (∑ x ∈ S, ψ (x-base) * μpair μ (g*a) (g*b) c d x) =
      ∑ r ∈ unitsMod g, (μ g:ℂ) * ∑ x ∈ S,
        if g ∣ a*x+(b-r) then ψ (x-base)*μpair μ a b c d x else 0 := by
    simp only [mul_sum]
    rw [sum_comm (s:=unitsMod g)]
    apply sum_congr rfl
    intro x _
    rw [μpair,mul_assoc g,← mul_add,units_expand hμ hg,sum_mul,mul_sum]
    refine sum_congr rfl ?_
    intro r _
    rw [← add_sub_assoc]
    unfold μpair
    split <;> ring
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B) ?_).trans ?_)
  · intro r _
    rw [norm_mul]
    exact (mul_le_mul (mu_bdd hμ g) (project H g a (b-r) hg.ne_zero ψ hψ)
      (norm_nonneg _) zero_le_one).trans (by simp)
  · have hcard : (unitsMod g).card ≤ 3^g.natDegree := by
      rw [← rem_card]
      exact card_le_card (filter_subset _ _)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hb

theorem Uniform.swap {μ : Poly3 → ℤ} {a b c d base : Poly3} {S : Finset Poly3}
    {B : ℝ} (H : Uniform S base (μpair μ a b c d) B) :
    Uniform S base (μpair μ c d a b) B := by
  intro ψ hψ
  refine le_trans (le_of_eq ?_) (H ψ hψ)
  congr 1
  apply sum_congr rfl
  intro x _
  rw [μpair,μpair,mul_comm (μ (c*x+d):ℂ)]

end Retained
