module

public import Cells

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

def entry (M : Finset Poly3) (z h : Poly3) (ψ : Poly3 → ℂ) (w : Poly3 → ℤ)
    (n : ℕ) (r s : Poly3) : ℂ :=
  ∑ f ∈ fiber M r s z h, ψ (f-X^n) * (w (f /ₘ r) : ℂ) * (w ((z*f+h) /ₘ s) : ℂ)

/-- Only the unmixed part of input 6 is used. No other cancellation is assumed. -/
def PairBound (w : Poly3 → ℤ) (ε δ B : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ a b c d : Poly3, a ≠ 0 → c ≠ 0 → a*d-c*b ≠ 0 →
    (a.natDegree : ℝ) ≤ ε*N → (c.natDegree : ℝ) ≤ ε*N →
    (∀ x ∈ boxSet N, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree) →
    (∀ x ∈ boxSet N, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree) →
    ∀ χ : Poly3 → ℂ, IsUnitaryAddChar χ →
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ boxSet N,
      χ (x-X^N) * (w (a*x+b) : ℂ) * (w (c*x+d) : ℂ)‖ ≤ B * (3 : ℝ)^(-(δ*N))

theorem pullback (ψ : Poly3 → ℂ) (hψ : IsUnitaryAddChar ψ) (L : Poly3) :
    IsUnitaryAddChar (fun t => ψ (L*t)) :=
  ⟨by simp [hψ.1], fun x y => by simp only [mul_add,hψ.2.1],fun _ => hψ.2.2 _⟩

theorem Chart.expand {M : Finset Poly3} {r s z h : Poly3} {i N : ℕ}
    (P : Chart M r s z h i N) (ψ : Poly3 → ℂ) (hψ : IsUnitaryAddChar ψ)
    (w : Poly3 → ℤ) (n : ℕ) :
    entry M z h ψ w n r s = ψ (P.u + P.L*X^N-X^n) *
      ∑ x ∈ boxSet N, ψ (P.L*(x-X^N)) * (w (P.a*x+P.b) : ℂ) * (w (P.c*x+P.d) : ℂ) := by
  unfold entry
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun x _ => P.u + P.L*x) P.into ?_ ?_ ?_
  · intro x _ y _ he
    exact mul_left_cancel₀ P.step_ne (add_left_cancel he)
  · intro f hf
    obtain ⟨x,hx,e⟩ := P.onto f hf
    exact ⟨x,hx,e⟩
  · intro x _
    rw [P.fst,P.snd, ← mul_assoc, ← mul_assoc, ← hψ.2.1]
    rw [show P.u + P.L*X^N-X^n + P.L*(x-X^N) = P.u+P.L*x-X^n by ring]

theorem unscale {N : ℕ} {Z : ℂ} {B δ : ℝ}
    (hb : ‖((3 : ℂ)^N)⁻¹ * Z‖ ≤ B * (3 : ℝ)^(-(δ*N))) :
    ‖Z‖ ≤ B * (3 : ℝ)^((N : ℝ)*(1-δ)) := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  rw [show (N : ℝ)*(1-δ) = N + -(δ*N) by ring, Real.rpow_add (by norm_num : (0:ℝ) < 3),
    Real.rpow_natCast]
  ring

theorem Chart.bound {M : Finset Poly3} {r s z h : Poly3} {n k i N : ℕ}
    {ψ : Poly3 → ℂ} {w : Poly3 → ℤ} {ε δ B : ℝ}
    (P : Chart M r s z h i N) (hm : IsMonicDegFinset M n)
    (hr : r.Monic ∧ r.natDegree = k) (hs : s.Monic ∧ s.natDegree = k)
    (hz : ∀ f ∈ M, z*f+h ∈ M) (hψ : IsUnitaryAddChar ψ)
    (hn : k+i+N = n) (hN : 1 ≤ N) (hsmall : (i : ℝ) ≤ ε*N)
    (H : PairBound w ε δ B) :
    ‖entry M z h ψ w n r s‖ ≤ B * (3 : ℝ)^((N : ℝ)*(1-δ)) := by
  rw [P.expand ψ hψ, norm_mul, hψ.2.2, one_mul]
  apply unscale
  have hx : ∀ x ∈ boxSet N, P.u + P.L*x ∈ M :=
    fun x h => (Finset.mem_filter.mp (P.into x h)).1
  refine H N hN P.a P.b P.c P.d P.slopeA.1 P.slopeC.1 P.det
    (by rwa [P.slopeA.2]) (by rwa [P.slopeC.2]) ?_ ?_ _ (pullback ψ hψ P.L)
  · intro x h
    rw [← P.fst, P.slopeA.2, show N+i = n-k by omega]
    exact quotient_monic ((hm _).mp (hx x h)) hr (by omega)
  · intro x h
    rw [← P.snd, P.slopeC.2, show N+i = n-k by omega]
    exact quotient_monic ((hm _).mp (hz _ (hx x h))) hs (by omega)

end Retained
