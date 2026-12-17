module

public import Center

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

/-- Express a pair of slopes using a common nonzero scale and coprime monics. -/
theorem normalize_slopes {a c : Poly3} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ (t M D : Poly3) (σ : ZMod 3), t ≠ 0 ∧ M.Monic ∧ D.Monic ∧ IsCoprime D M ∧
      (σ = 1 ∨ σ = -1) ∧ a = M*t ∧ c = C σ*D*t := by
  obtain ⟨g,r,s,hg,ar,cs,cop⟩ := split_pair (q:=c) ha
  have hr : r ≠ 0 := fun e => ha (by rw [ar,e,mul_zero])
  have hs : s ≠ 0 := fun e => hc (by rw [cs,e,mul_zero])
  let σ := s.leadingCoeff / r.leadingCoeff
  have lcr := leadingCoeff_ne_zero.mpr hr
  have lcs := leadingCoeff_ne_zero.mpr hs
  have hσ : σ = 1 ∨ σ = -1 := by
    have nz : σ ≠ 0 := div_ne_zero lcs lcr
    exact (show ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 by decide) σ nz
  have cp : IsCoprime (normalize s) (normalize r) :=
    cop.symm.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr dvd_rfl) |>.of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr dvd_rfl)
  refine ⟨C r.leadingCoeff*g,normalize r,normalize s,σ,
    mul_ne_zero (C_ne_zero.mpr lcr) hg.ne_zero,monic_normalize hr,monic_normalize hs,cp,hσ,?_,?_⟩
  · rw [ar,← mul_assoc,mul_comm (normalize r),leadingCoeff_mul_normalize,mul_comm]
  · have he : C σ*C r.leadingCoeff = C s.leadingCoeff := by
      rw [← map_mul,div_mul_cancel₀ _ lcr]
    rw [cs,show C σ*normalize s*(C r.leadingCoeff*g) =
      C σ*C r.leadingCoeff*normalize s*g by ring,he,leadingCoeff_mul_normalize,mul_comm]

theorem sign_degree {σ : ZMod 3} (hσ : σ = 1 ∨ σ = -1) (D : Poly3) :
    (C σ*D).natDegree = D.natDegree := natDegree_C_mul (by rcases hσ with rfl|rfl <;> simp)

theorem sign_ne {σ : ZMod 3} (hσ : σ = 1 ∨ σ = -1) {D : Poly3} (hd : D.Monic) :
    C σ*D ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by rcases hσ with rfl|rfl <;> simp)) hd.ne_zero

theorem det_coprime {σ : ZMod 3} {M D b d : Poly3}
    (hσ : σ = 1 ∨ σ = -1) (cp : IsCoprime D M)
    (hm : IsCoprime M b) (hd : IsCoprime D d) :
    IsCoprime (D*M) (M*d-C σ*D*b) := by
  apply IsCoprime.mul_left
  · rw [show M*d-C σ*D*b = M*d+D*(-C σ*b) by ring]
    exact (cp.mul_right hd).add_mul_left_right _
  · have cc : IsCoprime M (C σ*D) := by
      rcases hσ with rfl|rfl
      · simpa using cp.symm
      · simpa using cp.symm.neg_right
    rw [show M*d-C σ*D*b = -(C σ*D*b)+M*d by ring]
    exact (cc.mul_right hm).neg_right.add_mul_left_right _

/-- An affine form on the smaller box extends to a form monic everywhere on
the larger box. Verifying its value at the center suffices. -/
def intercept (N : ℕ) (a b t : Poly3) :=
  a*t*X^N + b - a*X^(N+t.natDegree)

theorem intercept_eval {N : ℕ} (a b t x : Poly3) :
    a*embed N t x + intercept N a b t = a*t*x+b := by
  unfold embed intercept
  ring

theorem intercept_monic {N : ℕ} {a b t : Poly3} (ha : a ≠ 0) (ht : t ≠ 0)
    (h : (a*t*X^N+b).Monic ∧ (a*t*X^N+b).natDegree = N+(a*t).natDegree)
    (y : Poly3) (hy : y ∈ boxSet (N+t.natDegree)) :
    (a*y+intercept N a b t).Monic ∧
      (a*y+intercept N a b t).natDegree = N+t.natDegree+a.natDegree := by
  apply propagate ha (center_mem _) ((box_spec _ _).mp hy)
  rw [show a*X^(N+t.natDegree)+intercept N a b t = a*t*X^N+b by unfold intercept; ring]
  rw [natDegree_mul ha ht,show N+(a.natDegree+t.natDegree) = N+t.natDegree+a.natDegree by omega] at h
  exact h

end Retained
