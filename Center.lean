module

public import ReverseBridge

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

theorem low_diff {x y : Poly3} {N : ℕ} (hx : x.Monic ∧ x.natDegree = N)
    (hy : y.Monic ∧ y.natDegree = N) : (x-y).degree < N := by
  have dx : x.degree = N := by rw [degree_eq_natDegree hx.1.ne_zero,hx.2]
  have dy : y.degree = N := by rw [degree_eq_natDegree hy.1.ne_zero,hy.2]
  exact (degree_sub_lt_left (dx.trans dy.symm) hx.1.ne_zero
    (hx.1.leadingCoeff.trans hy.1.leadingCoeff.symm)).trans_eq dx

theorem center_mem (n : ℕ) : (X^n : Poly3).Monic ∧ (X^n : Poly3).natDegree = n :=
  ⟨monic_X_pow _,natDegree_X_pow _⟩

theorem low_mul {t u : Poly3} {N : ℕ} (ht : t ≠ 0) :
    (t*u).degree < ↑(N+t.natDegree) ↔ u.degree < N := by
  by_cases h : u = 0
  · simp [h]
  rw [degree_eq_natDegree (mul_ne_zero ht h),degree_eq_natDegree h,
    natDegree_mul ht h]
  exact_mod_cast (show t.natDegree + u.natDegree < N + t.natDegree ↔ u.natDegree < N by omega)

theorem translate_low {y u : Poly3} {N : ℕ} (hy : y.Monic ∧ y.natDegree = N)
    (hu : u.degree < N) : (y+u).Monic ∧ (y+u).natDegree = N := by
  have h : u.degree < y.degree := by rwa [degree_eq_natDegree hy.1.ne_zero,hy.2]
  rw [Monic.def, leadingCoeff_add_of_degree_lt' h, natDegree_add_eq_left_of_degree_lt h]
  exact ⟨hy.1.leadingCoeff,hy.2⟩

theorem propagate {a b x y : Poly3} {N : ℕ} (ha : a ≠ 0)
    (hx : x.Monic ∧ x.natDegree = N) (hy : y.Monic ∧ y.natDegree = N)
    (hf : (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree) :
    (a*y+b).Monic ∧ (a*y+b).natDegree = N+a.natDegree := by
  rw [show a*y+b = a*x+b + a*(y-x) by ring]
  exact translate_low hf ((low_mul ha).mpr (low_diff hy hx))

def embed (N : ℕ) (t x : Poly3) := X^(N+t.natDegree) + t*(x-X^N)

theorem embed_spec {t : Poly3} {N : ℕ} (ht : t ≠ 0) {x : Poly3}
    (hx : x.Monic ∧ x.natDegree = N) :
    embed N t x ∈ boxSet (N+t.natDegree) := by
  apply (box_spec _ _).mpr
  exact translate_low (center_mem _) ((low_mul ht).mpr (low_diff hx (center_mem N)))

theorem embed_surj {t y : Poly3} {N : ℕ} (ht : t ≠ 0)
    (hy : y ∈ boxSet (N+t.natDegree)) (dv : t ∣ y-X^(N+t.natDegree)) :
    ∃ x : Poly3, (x.Monic ∧ x.natDegree = N) ∧ embed N t x = y := by
  obtain ⟨w,hw⟩ := dv
  have hl := low_diff ((box_spec _ _).mp hy) (center_mem _)
  rw [hw] at hl
  refine ⟨X^N+w,translate_low (center_mem _) ((low_mul ht).mp hl),?_⟩
  unfold embed
  rw [add_sub_cancel_left,← hw]
  abel

/-- A linear retraction on the image, giving an extension of every source twist. -/
theorem extend_char {t : Poly3} {ψ : Poly3 → ℂ} (ht : t ≠ 0) (hψ : IsUnitaryAddChar ψ) :
    ∃ χ : Poly3 → ℂ, IsUnitaryAddChar χ ∧ ∀ z, χ (t*z) = ψ z := by
  let a := C t.leadingCoeff
  let u := C t.leadingCoeff⁻¹
  have hu : u*a = 1 := by
    unfold u a
    rw [← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ht),map_one]
  refine ⟨fun x => ψ (u*(x /ₘ normalize t)),⟨?_,?_,fun _ => hψ.2.2 _⟩,?_⟩
  · simp [hψ.1]
  · intro x y
    simp only [add_divByMonic,mul_add,hψ.2.1]
  · intro z
    have e : t*z = normalize t*(a*z) := by
      rw [← mul_assoc,mul_comm (normalize t),show a*normalize t = t from leadingCoeff_mul_normalize _]
    change ψ (u*((t*z) /ₘ normalize t)) = ψ z
    rw [e,mul_divByMonic_cancel_left _ (monic_normalize ht),← mul_assoc,hu,one_mul]

def Uniform (M : Finset Poly3) (base : Poly3) (w : Poly3 → ℂ) (B : ℝ) : Prop :=
  ∀ ψ : Poly3 → ℂ, IsUnitaryAddChar ψ → ‖∑ x ∈ M, ψ (x-base)*w x‖ ≤ B

theorem descend {N : ℕ} {t : Poly3} {W : Poly3 → ℂ} {B : ℝ} {M : Finset Poly3}
    (ht : t ≠ 0) (hm : IsMonicDegFinset M N)
    (H : Uniform (boxSet (N+t.natDegree)) (X^(N+t.natDegree)) W B) :
    Uniform M (X^N) (fun x => W (embed N t x)) B := by
  intro ψ hψ
  obtain ⟨χ,hχ,ext⟩ := extend_char ht hψ
  have hb := project H t 1 (-(X^(N+t.natDegree))) ht χ hχ
  simp only [one_mul,← sub_eq_add_neg,← sum_filter] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  refine sum_bij (fun x _ => embed N t x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨embed_spec ht ((hm _).mp hx), by
      rw [embed,add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  · intro x _ y _ e
    exact sub_left_inj.mp (mul_left_cancel₀ ht (add_left_cancel e))
  · intro y hy
    obtain ⟨hy',dv⟩ := mem_filter.mp hy
    obtain ⟨x,hx,eq⟩ := embed_surj ht hy' dv
    exact ⟨x,(hm x).mpr hx,eq⟩
  · intro x _
    simp only [embed,add_sub_cancel_left,ext]

end Retained
