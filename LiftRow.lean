module

public import Residues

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

def divided (a b c d : Poly3) (w μ : Poly3 → ℤ) (ψ : Poly3 → ℂ)
    (N : ℕ) (q x : Poly3) : ℂ :=
  if q ∣ c*x+d then
    ψ (x-X^N) * (w (a*x+b) : ℂ) * (μ ((c*x+d) /ₘ q) : ℂ)
  else 0

theorem single_residue {w μ : Poly3 → ℤ} {ε δ B : ℝ}
    (H : Corr w μ ε δ B) (hB : 0 < B)
    {N : ℕ} {M : Finset Poly3} {a b c d q u : Poly3} {ψ : Poly3 → ℂ}
    (hm : IsMonicDegFinset M N)
    (ha : a ≠ 0) (hc : c ≠ 0) (det : a*d-c*b ≠ 0)
    (ma : ∀ x ∈ M, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree)
    (mc : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree)
    (hψ : IsUnitaryAddChar ψ)
    (hq : q.Monic) (hu : u ∈ remainders q.natDegree)
    (hlt : q.natDegree < N)
    (sa : (a.natDegree : ℝ)+q.natDegree ≤ ε*((N-q.natDegree : ℕ):ℝ))
    (sc : (c.natDegree : ℝ) ≤ ε*((N-q.natDegree : ℕ):ℝ)) :
    ‖∑ y ∈ boxSet (N-q.natDegree), divided a b c d w μ ψ N q (u+q*y)‖ ≤
      B * (3:ℝ)^(((N-q.natDegree : ℕ):ℝ)*(1-δ)) := by
  let n := N-q.natDegree
  have eq (y : Poly3) : c*(u+q*y)+d = c*u+d + q*(c*y) := by ring
  by_cases hd : q ∣ c*u+d
  · obtain ⟨v,hv⟩ := hd
    have first (y : Poly3) : a*(u+q*y)+b = a*q*y+(a*u+b) := by ring
    have second (y : Poly3) : c*(u+q*y)+d = q*(c*y+v) := by rw [eq,hv]; ring
    have det' : a*q*v-c*(a*u+b) ≠ 0 := by
      rw [mul_assoc,← hv,show a*(c*u+d)-c*(a*u+b) = a*d-c*b by ring]
      exact det
    have da : (a*q).natDegree = a.natDegree+q.natDegree := natDegree_mul ha hq.ne_zero
    have fa (y : Poly3) (hy : y ∈ boxSet n) :
        (a*q*y+(a*u+b)).Monic ∧ (a*q*y+(a*u+b)).natDegree = n+(a*q).natDegree := by
      rw [← first,da,show n+(a.natDegree+q.natDegree) = N+a.natDegree by unfold n; omega]
      exact ma _ (rem_into hm hq hlt.le hu hy)
    have fc (y : Poly3) (hy : y ∈ boxSet n) :
        (c*y+v).Monic ∧ (c*y+v).natDegree = n+c.natDegree := by
      have res := quotient_monic (mc _ (rem_into hm hq hlt.le hu hy)) ⟨hq,rfl⟩ (by omega)
      rw [second,mul_divByMonic_cancel_left _ hq] at res
      rwa [show n+c.natDegree = N+c.natDegree-q.natDegree by unfold n; omega]
    have bound := unscale (H n (by unfold n; omega) _ (box_spec n) _ _ _ _
      (mul_ne_zero ha hq.ne_zero) hc det' (by rwa [da,Nat.cast_add]) sc fa fc _
        (pullback ψ hψ q))
    have identity :
        (∑ y ∈ boxSet n, divided a b c d w μ ψ N q (u+q*y)) =
        ψ (u+q*X^n-X^N) * ∑ y ∈ boxSet n, ψ (q*(y-X^n)) *
          (w (a*q*y+(a*u+b)) : ℂ) * (μ (c*y+v) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro y _
      rw [divided,first,second,ite_eq_left (dvd_mul_right _ _),
        mul_divByMonic_cancel_left _ hq,← mul_assoc,← mul_assoc,← hψ.2.1,
        show u+q*X^n-X^N+q*(y-X^n) = u+q*y-X^N by ring]
    rw [identity,norm_mul,hψ.2.2,one_mul]
    exact bound
  · have zero (y : Poly3) : divided a b c d w μ ψ N q (u+q*y) = 0 := by
      unfold divided
      rw [eq]
      split
      · next h => exact (hd ((dvd_add_left (dvd_mul_right q (c*y))).mp h)).elim
      · rfl
    rw [sum_eq_zero (fun y _ => zero y),norm_zero]
    positivity

theorem all_residues {w μ : Poly3 → ℤ} {ε δ B : ℝ}
    (H : Corr w μ ε δ B) (hB : 0 < B)
    {N : ℕ} {M : Finset Poly3} {a b c d q : Poly3} {ψ : Poly3 → ℂ}
    (hm : IsMonicDegFinset M N)
    (ha : a ≠ 0) (hc : c ≠ 0) (det : a*d-c*b ≠ 0)
    (ma : ∀ x ∈ M, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree)
    (mc : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree)
    (hψ : IsUnitaryAddChar ψ)
    (hq : q.Monic) (hlt : q.natDegree < N)
    (sa : (a.natDegree : ℝ)+q.natDegree ≤ ε*((N-q.natDegree : ℕ):ℝ))
    (sc : (c.natDegree : ℝ) ≤ ε*((N-q.natDegree : ℕ):ℝ)) :
    ‖∑ x ∈ M, divided a b c d w μ ψ N q x‖ ≤
      B * (3:ℝ)^((N:ℝ)-δ*(N-(q.natDegree:ℝ))) := by
  rw [split_box hm hq hlt.le]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun u hu =>
    single_residue H hB hm ha hc det ma mc hψ hq hu hlt sa sc)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,rem_card,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,
    mul_left_comm,← Real.rpow_add (by norm_num : (0:ℝ) < 3),Nat.cast_sub hlt.le]
  ring_nf

end Retained
