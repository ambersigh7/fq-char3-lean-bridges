module

public import RetainedBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained
open scoped Classical

/-- Orthogonal projection onto a residue condition costs no loss for a bound
uniform over all additive twists. The polynomial q need not be squarefree. -/
theorem project {M : Finset Poly3} {w : Poly3 → ℂ} {B : ℝ} {base : Poly3}
    (hb : ∀ ψ : Poly3 → ℂ, IsUnitaryAddChar ψ →
      ‖∑ x ∈ M, ψ (x-base)*w x‖ ≤ B)
    (q c d : Poly3) (hq : q ≠ 0) (ψ : Poly3 → ℂ) (hψ : IsUnitaryAddChar ψ) :
    ‖∑ x ∈ M, if q ∣ c*x+d then ψ (x-base)*w x else 0‖ ≤ B := by
  classical
  let _ : Fintype (AdjoinRoot q) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis hq).basis.equivFun.symm.toEquiv
  let π := AdjoinRoot.mk q
  let twist (χ : AddChar (AdjoinRoot q) ℂ) (x : Poly3) := ψ x * χ (π (c*x))
  have ht (χ) : IsUnitaryAddChar (twist χ) := by
    refine ⟨by simp [twist,hψ.1],?_,fun u => by simp [twist,hψ.2.2]⟩
    intro u v
    simp only [twist,mul_add,map_add,hψ.2.1,AddChar.map_add_eq_mul]
    ring
  let F (χ : AddChar (AdjoinRoot q) ℂ) :=
    χ (π (c*base+d)) * ∑ x ∈ M, twist χ (x-base)*w x
  have hf (χ) : ‖F χ‖ ≤ B := by
    unfold F
    rw [norm_mul, AddChar.norm_apply, one_mul]
    exact hb _ (ht χ)
  have e : ∑ χ, F χ = (Fintype.card (AdjoinRoot q) : ℂ) *
      ∑ x ∈ M, if q ∣ c*x+d then ψ (x-base)*w x else 0 := by
    unfold F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    have split (χ : AddChar (AdjoinRoot q) ℂ) :
        χ (π (c*base+d)) * (twist χ (x-base)*w x) =
          χ (π (c*x+d)) * (ψ (x-base)*w x) := by
      have he : c*base+d + c*(x-base) = c*x+d := by ring
      unfold twist
      rw [← he,map_add π (c*base+d) (c*(x-base)),AddChar.map_add_eq_mul χ (π (c*base+d))]
      ring
    simp only [split, ← Finset.sum_mul, AddChar.sum_apply_eq_ite, π, AdjoinRoot.mk_eq_zero]
    split <;> simp
  have htot : ‖∑ χ, F χ‖ ≤ (Fintype.card (AdjoinRoot q) : ℝ)*B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun χ _ => hf χ)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,AddChar.card_eq,nsmul_eq_mul]
  rw [e,norm_mul,Complex.norm_natCast] at htot
  exact le_of_mul_le_mul_left htot (Nat.cast_pos.mpr Fintype.card_pos)

end Retained
