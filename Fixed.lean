module

public import Primitive

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

def μpair (μ : Poly3 → ℤ) (a b c d x : Poly3) : ℂ := (μ (a*x+b):ℂ)*(μ (c*x+d):ℂ)

def NormalBound (B δ : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (μ : Poly3 → ℤ), IsPolyMuSpec μ →
    ∀ (M D b d : Poly3) (σ : ZMod 3),
      M.Monic → D.Monic → IsCoprime D M → (σ = 1 ∨ σ = -1) →
      M*d-C σ*D*b ≠ 0 → IsCoprime (D*M) (M*d-C σ*D*b) →
      (M.natDegree:ℝ) ≤ (N:ℝ)/128 → (D.natDegree:ℝ) ≤ (N:ℝ)/128 →
      (∀ y ∈ boxSet N, (M*y+b).Monic ∧ (M*y+b).natDegree = N+M.natDegree) →
      (∀ y ∈ boxSet N, (C σ*D*y+d).Monic ∧ (C σ*D*y+d).natDegree = N+D.natDegree) →
      Uniform (boxSet N) (X^N) (μpair μ M b (C σ*D) d) (B*(3:ℝ)^((N:ℝ)*(1-δ)))

theorem fixed_normal (H : FixedProgressionPelletBoundInput) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ NormalBound B δ := by
  obtain ⟨B,δ,hB,hδ,h⟩ := H (1/2) (by norm_num) (by norm_num)
  refine ⟨B,δ,hB,hδ,?_⟩
  intro N hN μ hμ M D b d σ mM mD cp hs hn co eM eD f g ψ hψ
  let n := N + D.natDegree + M.natDegree
  have en : (n:ℝ) = (N:ℝ)+D.natDegree+M.natDegree := by unfold n; push_cast; rfl
  have bn : 19*((D.natDegree:ℝ)+M.natDegree)+6*min (D.natDegree:ℝ) M.natDegree ≤
      (1-(1:ℝ)/2)*n := by
    linarith [min_le_left (D.natDegree:ℝ) (M.natDegree:ℝ),Nat.cast_nonneg (α:=ℝ) N]
  have e : n - D.natDegree - M.natDegree = N := by unfold n; omega
  have val := h n D.natDegree M.natDegree (by unfold n; omega) (by unfold n; omega)
    bn (boxSet N) (by rw [e]; exact box_spec _) μ hμ D M b d (M*d-C σ*D*b) σ hs hn
    mD rfl mM rfl cp co (by ring)
    (by
      intro x hx
      rw [show n - D.natDegree = N + M.natDegree by unfold n; omega,
        show n - M.natDegree = N + D.natDegree by unfold n; omega]
      exact ⟨(f x hx).1,(f x hx).2,g x hx⟩)
    ψ hψ.1 hψ.2.1 hψ.2.2
  rw [e] at val
  have nn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by unfold n; omega)
  simp only [μpair,← mul_assoc]
  exact unscale (val.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (mul_le_mul_of_nonneg_left nn hδ.le))) hB.le))

def slope (δ : ℝ) := min (1/128) (δ/4)

theorem slope_pos {δ : ℝ} (hδ : 0 < δ) : 0 < slope δ := lt_min (by norm_num) (by positivity)

theorem primitive_bound {B δ : ℝ} (H : NormalBound B δ) (hB : 0 < B) (hδ : 0 < δ)
    {N : ℕ} {S : Finset Poly3} {a b c d : Poly3} {μ : Poly3 → ℤ}
    (hN : 1 ≤ N) (hm : IsMonicDegFinset S N) (hμ : IsPolyMuSpec μ)
    (ha : a ≠ 0) (hc : c ≠ 0) (det : a*d-c*b ≠ 0)
    (ca : IsCoprime a b) (cc : IsCoprime c d)
    (da : (a.natDegree:ℝ) ≤ slope δ*N) (dc : (c.natDegree:ℝ) ≤ slope δ*N)
    (ma : ∀ x ∈ S, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree)
    (mc : ∀ x ∈ S, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree) :
    Uniform S (X^N) (μpair μ a b c d) (B*(3:ℝ)^((N:ℝ)*(1-3*slope δ))) := by
  obtain ⟨t,M,D,σ,ht,mM,mD,cp,hs,ar,cr⟩ := normalize_slopes ha hc
  have ha' := sign_ne hs mD
  have dm : a.natDegree = M.natDegree + t.natDegree := by
    rw [ar,natDegree_mul mM.ne_zero ht]
  have dd : c.natDegree = D.natDegree + t.natDegree := by
    rw [cr,natDegree_mul ha' ht,sign_degree hs]
  rw [dm,Nat.cast_add] at da
  rw [dd,Nat.cast_add] at dc
  have sm := mul_le_mul_of_nonneg_right (show slope δ ≤ 1/128 from min_le_left _ _)
    (Nat.cast_nonneg N)
  have sd := mul_le_mul_of_nonneg_right (show slope δ ≤ δ/4 from min_le_right _ _)
    (Nat.cast_nonneg N)
  have t0 := Nat.cast_nonneg (α:=ℝ) t.natDegree
  have m0 := Nat.cast_nonneg (α:=ℝ) M.natDegree
  have b' : IsCoprime M b := by rw [ar] at ca; exact ca.of_mul_left_left
  have d' : IsCoprime D d := by rw [cr] at cc; exact cc.of_mul_left_left.of_mul_left_right
  have de : M*intercept N (C σ*D) d t - C σ*D*intercept N M b t = M*d-C σ*D*b := by
    unfold intercept; ring
  have nz : M*d-C σ*D*b ≠ 0 := by
    intro h
    apply det
    rw [ar,cr]
    linear_combination t*h
  have x0 := (hm _).mpr (center_mem N)
  have u := H (N+t.natDegree) (by omega) μ hμ M D (intercept N M b t)
    (intercept N (C σ*D) d t) σ mM mD cp hs (by rwa [de])
    (by rw [de]; exact det_coprime hs cp b' d') (by push_cast; linarith) (by push_cast; linarith)
    (intercept_monic mM.ne_zero ht (by rw [← ar]; exact ma _ x0))
    (by
      have f := intercept_monic (N:=N) (b:=d) ha' ht (by rw [← cr]; exact mc _ x0)
      rw [sign_degree hs] at f
      exact f)
  intro ψ hψ
  have z := descend ht hm u ψ hψ
  simp only [μpair,intercept_eval,← ar,← cr] at z
  refine z.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
  rw [Nat.cast_add]
  linarith [mul_nonneg hδ.le t0]

end Retained
