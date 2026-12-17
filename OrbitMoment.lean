module

public import OrbitBase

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

def inner (r : K) := wave ψ ψ (fun x => (x^2)⁻¹) r
def T (k : K) := wave ψ (inner ψ) (fun x => x⁻¹) k
def roots (a : K) := (nz K).filter (fun u => u^2 = a)

theorem inner_sum (hn : ∃ x, ψ x ≠ 1) : ∑ r ∈ nz K, inner ψ r = 1 := by
  unfold inner
  rw [wave_sum ψ hn, sum_char ψ hn,neg_neg]
  exact fun x hx => inv_ne_zero (pow_ne_zero _ (mem_nz.mp hx))

theorem first (hn : ∃ x, ψ x ≠ 1) : ∑ k ∈ nz K, T ψ k = -1 := by
  unfold T
  rw [wave_sum ψ hn,inner_sum ψ hn]
  exact fun x hx => inv_ne_zero (mem_nz.mp hx)

omit [Fintype K] [DecidableEq K] in
theorem scaled_sq {i u a : K} (hi : i ≠ 0) (hu : u ≠ 0) :
    (i^2)⁻¹ = a*((i*u)^2)⁻¹ ↔ u^2 = a := by
  field_simp

theorem inner_pairs (hn : ∃ x, ψ x ≠ 1) (a : K) :
    (∑ i ∈ nz K, ∑ j ∈ nz K,
      if (i^2)⁻¹ = a*(j^2)⁻¹ then ψ i * conj (ψ j) else 0) =
    (if a = 1 then (Fintype.card K:ℂ) else 0) - (roots a).card := by
  calc
    _ = ∑ i ∈ nz K, ∑ u ∈ roots a, ψ (i*(1-u)) := by
      apply sum_congr rfl
      intro i hi
      rw [← permute (mem_nz.mp hi) (fun j =>
        if (i^2)⁻¹ = a*(j^2)⁻¹ then ψ i * conj (ψ j) else 0), roots,sum_filter]
      apply sum_congr rfl
      intro u hu
      simp only [scaled_sq (a:=a) (mem_nz.mp hi) (mem_nz.mp hu),
        conj_char,← ψ.map_add_eq_mul,show i*(1-u) = i + -(i*u) by ring]
    _ = _ := by
      rw [sum_comm]
      simp only [orth ψ hn,sub_eq_zero, sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      congr 1
      by_cases h : a = 1
      · subst a
        simp [roots]
      · rw [ite_eq_right h]
        apply sum_eq_zero
        intro u hu
        have ne : 1 ≠ u := by
          intro eu
          have e := (mem_filter.mp hu).2
          rw [← eu,one_pow] at e
          exact h e.symm
        exact ite_eq_right ne

theorem ac_inner (hn : ∃ x, ψ x ≠ 1) (a : K) :
    ac (inner ψ) a = (Fintype.card K:ℂ) *
      ((if a = 1 then (Fintype.card K:ℂ) else 0) - (roots a).card) - 1 := by
  change ac (wave ψ ψ (fun x => (x^2)⁻¹)) a = _
  rw [wave_ac ψ hn,inner_pairs ψ hn,sum_char ψ hn]
  simp

theorem ac_inv (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) {a : K} (ha : a ≠ 0) :
    ac (wave ψ w (fun x => x⁻¹)) a =
      (Fintype.card K:ℂ)*ac w a - (∑ x ∈ nz K, w x)*conj (∑ x ∈ nz K, w x) := by
  rw [wave_ac ψ hn]
  unfold ac
  congr 2
  apply sum_congr rfl
  intro i hi
  have hi' := mem_nz.mp hi
  have eq (j : K) (hj : j ≠ 0) : i⁻¹ = a*j⁻¹ ↔ j = a*i := by field_simp
  have hm := mem_nz.mpr (mul_ne_zero ha hi')
  rw [sum_eq_single_of_mem (a*i) hm,ite_eq_left ((eq _ (mem_nz.mp hm)).mpr rfl)]
  intro j hj ne
  exact ite_eq_right (mt (eq j (mem_nz.mp hj)).mp ne)

/-- Exact multiplicative autocorrelation at *every* nonzero shift. -/
theorem autocorrelation (hn : ∃ x, ψ x ≠ 1) {a : K} (ha : a ≠ 0) :
    ac (T ψ) a = (Fintype.card K:ℂ)^2 *
      ((if a = 1 then (Fintype.card K:ℂ) else 0) - (roots a).card) -
        Fintype.card K - 1 := by
  change ac (wave ψ (inner ψ) (fun x => x⁻¹)) a = _
  rw [ac_inv ψ hn _ ha,ac_inner ψ hn,inner_sum ψ hn,map_one]
  ring

theorem two_roots (hchar : ringChar K = 3) : (roots (1:K)).card = 2 := by
  have neg : (-1:K) ≠ 1 := by
    have h := three_eq_zero_of_ringChar_three hchar
    intro eq
    have hh : (1:K) = 0 := by linear_combination h + eq
    exact one_ne_zero hh
  have eq : roots (1:K) = {-1,1} := by
    ext u
    simp only [roots,mem_filter,mem_nz,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      exact (sq_eq_one_iff.mp h).symm
    · rintro (rfl|rfl) <;> simp
  rw [eq,card_insert_of_notMem (by simpa using neg),card_singleton]

theorem second (hn : ∃ x, ψ x ≠ 1) (hchar : ringChar K = 3) :
    ∑ k ∈ nz K, ‖T ψ k‖^2 =
      (Fintype.card K:ℝ)^3 - 2*(Fintype.card K:ℝ)^2 - Fintype.card K - 1 := by
  have h := autocorrelation ψ hn (one_ne_zero (α:=K))
  rw [two_roots hchar,ite_eq_left rfl] at h
  simp only [ac,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  ring

end Orbit
