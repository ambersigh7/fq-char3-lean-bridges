module

public import FqChar3ExpChowla.LocalTorusAndPellet

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Finset FqChar3ExpChowla
open scoped ComplexConjugate
noncomputable section
namespace Orbit
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def nz (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  univ.filter (fun x => x ≠ 0)

@[simp] theorem mem_nz {x : K} : x ∈ nz K ↔ x ≠ 0 := by simp [nz]

theorem permute {a : K} (ha : a ≠ 0) (F : K → ℂ) :
    ∑ x ∈ nz K, F (a*x) = ∑ y ∈ nz K, F y := by
  refine sum_bij (fun x _ => a*x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_nz.mpr (mul_ne_zero ha (mem_nz.mp hx))
  · intro x _ y _ e
    exact mul_left_cancel₀ ha e
  · intro y hy
    exact ⟨y/a,mem_nz.mpr (div_ne_zero (mem_nz.mp hy) ha),by field_simp⟩

variable (ψ : AddChar K ℂ)

theorem sum_char (hn : ∃ x, ψ x ≠ 1) : ∑ x ∈ nz K, ψ x = -1 :=
  finite_field_addChar_sum_units_eq_neg_one K ψ ψ.map_zero_eq_one ψ.map_add_eq_mul hn

theorem orth (hn : ∃ x, ψ x ≠ 1) (b : K) :
    ∑ x ∈ nz K, ψ (x*b) = (if b=0 then (Fintype.card K:ℂ) else 0) - 1 := by
  by_cases h : b = 0
  · have e : nz K = univ.erase 0 := by ext; simp
    rw [e,ite_eq_left h,h]
    simp only [mul_zero,AddChar.map_zero_eq_one]
    have ss := sum_erase_add (univ : Finset K) (fun _ => (1:ℂ)) (mem_univ 0)
    rw [sum_const (s:=univ),card_univ,nsmul_eq_mul,mul_one] at ss
    exact eq_sub_of_add_eq ss
  · rw [ite_eq_right h,zero_sub]
    simp_rw [mul_comm _ b]
    exact (permute h ψ).trans (sum_char ψ hn)

omit [DecidableEq K] in
theorem conj_char (y : K) : conj (ψ y) = ψ (-y) := by
  have n : ψ y ≠ 0 := norm_ne_zero_iff.mp (by rw [ψ.norm_apply]; norm_num)
  apply mul_left_cancel₀ n
  rw [← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,ψ.norm_apply]
  simp

def wave (w : K → ℂ) (f : K → K) (k : K) :=
  ∑ x ∈ nz K, w x * ψ (k*f x)

def ac (w : K → ℂ) (a : K) :=
  ∑ x ∈ nz K, w x * conj (w (a*x))

theorem wave_sum (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) (f : K → K)
    (hf : ∀ x ∈ nz K, f x ≠ 0) :
    ∑ k ∈ nz K, wave ψ w f k = -(∑ x ∈ nz K, w x) := by
  unfold wave
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,orth ψ hn,ite_eq_right (hf i hi)]
  ring

theorem wave_ac (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) (f : K → K) (a : K) :
    ac (wave ψ w f) a = (Fintype.card K:ℂ) *
      (∑ i ∈ nz K, ∑ j ∈ nz K, if f i = a*f j then w i * conj (w j) else 0) -
      (∑ i ∈ nz K, w i) * conj (∑ j ∈ nz K, w j) := by
  unfold ac wave
  simp only [map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=nz K) (t:=nz K),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have eq (k : K) :
      w i*ψ (k*f i)*conj (w j*ψ (a*k*f j)) =
      w i*conj (w j)*ψ (k*(f i-a*f j)) := by
    rw [map_mul (starRingEnd ℂ),conj_char,show k*(f i-a*f j) = k*f i + -(a*k*f j) by ring,
      ψ.map_add_eq_mul]
    ring
  simp only [eq,← mul_sum,orth ψ hn,sub_eq_zero]
  split <;> ring

end Orbit
