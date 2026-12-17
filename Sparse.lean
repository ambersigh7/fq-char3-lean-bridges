module

public import Boxes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

/-- Transport the upstream Schur test to the actual finite indexing set. -/
theorem schur (S : Finset Poly3) (A : Poly3 → Poly3 → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (row : ∀ r ∈ S, ∑ s ∈ S, ‖A r s‖ ≤ R)
    (col : ∀ s ∈ S, ∑ r ∈ S, ‖A r s‖ ≤ R) (v : Poly3 → ℂ) :
    ∑ r ∈ S, ‖∑ s ∈ S, A r s * v s‖ ^ 2 ≤ R ^ 2 * ∑ s ∈ S, ‖v s‖ ^ 2 := by
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  have reindex {K : Type} [AddCommMonoid K] (f : Poly3 → K) :
      ∑ j : Fin m, f (e j) = ∑ j ∈ S, f j :=
    (Equiv.sum_comp e (fun x : S => f x)).trans (Finset.sum_coe_sort S f)
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun i j => A (e i) (e j))
  have hr : ∀ i, ∑ j, ‖D i j‖ ≤ R := fun i =>
    (reindex (fun s => ‖A (e i) s‖)).trans_le (row _ (e i).property)
  have hc : ∀ j, ∑ i, ‖D i j‖ ≤ R := fun j =>
    (reindex (fun r => ‖A r (e j)‖)).trans_le (col _ (e j).property)
  have test := complex_schur_and_retained_exponent.1 m m D R R hR hR hr hc (fun i => v (e i))
  have inner (i : Fin m) : ∑ j, D i j * v (e j) = ∑ s ∈ S, A (e i) s * v s :=
    reindex (fun s => A (e i) s * v s)
  simp only [inner] at test
  rw [← reindex (fun r => ‖∑ s ∈ S, A r s * v s‖ ^ 2),
    ← reindex (fun s => ‖v s‖ ^ 2),sq R]
  exact test

def Encoded (t : ℕ) (r s : Poly3) : Prop :=
  ∃ p ∈ boxSet t, ∃ q ∈ boxSet t, s*p = r*q

theorem Encoded.swap {t : ℕ} {r s : Poly3} (h : Encoded t r s) : Encoded t s r := by
  obtain ⟨p,hp,q,hq,he⟩ := h
  exact ⟨q,hq,p,hp,he.symm⟩

theorem line {S : Finset Poly3} {t : ℕ} {r : Poly3} {A : Poly3 → ℂ} {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ s ∈ S, A s ≠ 0 → Encoded t r s ∧ ‖A s‖ ≤ E) :
    ∑ s ∈ S, ‖A s‖ ≤ (3 : ℝ)^(2*t) * E := by
  classical
  let T := S.filter fun s => A s ≠ 0
  have hT : ∀ s ∈ T, Encoded t r s ∧ ‖A s‖ ≤ E := by
    intro s hs
    obtain ⟨hs',hne⟩ := Finset.mem_filter.mp hs
    exact h s hs' hne
  have ct : T.card ≤ 3 ^ (2*t) := neighbor_card (r:=r) (fun s hs => (hT s hs).1)
  calc
    _ = ∑ s ∈ T, ‖A s‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro s hs hns
      have hz : A s = 0 := by simpa [T, hs] using hns
      rw [hz,norm_zero]
    _ ≤ ∑ _ ∈ T, E := Finset.sum_le_sum (fun s hs => (hT s hs).2)
    _ = (T.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ct) hE

theorem sparse_bound {S : Finset Poly3} {t : ℕ} {A : Poly3 → Poly3 → ℂ} {E R : ℝ}
    (hE : 0 ≤ E) (hc : (3 : ℝ)^(2*t) * E ≤ R)
    (h : ∀ r ∈ S, ∀ s ∈ S, A r s ≠ 0 → Encoded t r s ∧ ‖A r s‖ ≤ E)
    (v : Poly3 → ℂ) :
    ∑ r ∈ S, ‖∑ s ∈ S, A r s * v s‖ ^ 2 ≤ R ^ 2 * ∑ s ∈ S, ‖v s‖ ^ 2 := by
  have hr := (mul_nonneg (by positivity : 0 ≤ (3 : ℝ)^(2*t)) hE).trans hc
  refine schur S A R hr ?_ ?_ v
  · intro r hr'
    exact (line hE (h r hr')).trans hc
  · intro s hs
    refine (line (r:=s) hE ?_).trans hc
    intro r hr' hn
    obtain ⟨enc,bd⟩ := h r hr' s hs hn
    exact ⟨enc.swap,bd⟩

end Retained
