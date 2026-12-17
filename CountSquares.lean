module

public import Decay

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

/-- Count by injecting the divisible values into the box of monic quotients.
This works even if c and q share a factor, and even above the degree cutoff. -/
theorem count_divisible {M : Finset Poly3} {c d q : Poly3} {L : ℕ}
    (hc : c ≠ 0) (hq : q.Monic)
    (hf : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = L) :
    ((M.filter fun x => q ∣ c*x+d).card : ℝ) ≤ (3:ℝ)^((L:ℝ)-q.natDegree) := by
  let S := M.filter fun x => q ∣ c*x+d
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx',dv⟩ := mem_filter.mp hx
    have hle : q.natDegree ≤ L := by
      rw [← (hf x hx').2]
      exact natDegree_le_of_dvd dv (hf x hx').1.ne_zero
    have hcard : S.card ≤ (boxSet (L-q.natDegree)).card := by
      refine card_le_card_of_injOn (fun y => (c*y+d) /ₘ q) ?_ ?_
      · intro y hy
        exact (box_spec _ _).mpr (quotient_monic (hf y (mem_filter.mp hy).1) ⟨hq,rfl⟩ hle)
      · intro y hy z hz he
        have back (u : Poly3) (hu : u ∈ S) : q*((c*u+d) /ₘ q) = c*u+d := by
          have hh := modByMonic_add_div (c*u+d) q
          rwa [(modByMonic_eq_zero_iff_dvd hq).mpr (mem_filter.mp hu).2,zero_add] at hh
        change (c*y+d) /ₘ q = (c*z+d) /ₘ q at he
        have eq := congrArg (fun w => q*w) he
        change q*((c*y+d) /ₘ q) = q*((c*z+d) /ₘ q) at eq
        rw [back y hy,back z hz] at eq
        exact mul_left_cancel₀ hc (add_right_cancel eq)
    rw [box_card] at hcard
    rw [← Nat.cast_sub hle,Real.rpow_natCast]
    exact_mod_cast hcard
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

def partSum (M : Finset Poly3) (c d base : Poly3) (w ψ : Poly3 → ℂ) (q : Poly3) :=
  ∑ x ∈ M, if q ∣ c*x+d then ψ (x-base)*w x else 0

theorem part_trivial {M : Finset Poly3} {c d base p : Poly3} {ψ w : Poly3 → ℂ} {N : ℕ}
    (hc : c ≠ 0) (hp : p.Monic)
    (hf : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree)
    (hψ : IsUnitaryAddChar ψ) (hw : ∀ x ∈ M, ‖w x‖ ≤ 1) :
    ‖partSum M c d base w ψ (p^2)‖ ≤ (3:ℝ)^((N:ℝ)+c.natDegree-2*p.natDegree) := by
  have count := count_divisible hc (hp.pow 2) hf
  rw [natDegree_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at count
  rw [partSum, ← sum_filter]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
  · intro x hx
    rw [norm_mul, hψ.2.2, one_mul]
    exact hw x (mem_filter.mp hx).1
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact count

theorem restrict_squarefree {M : Finset Poly3} {c d base : Poly3} {ψ w : Poly3 → ℂ}
    {N : ℕ} {B δ : ℝ} (hc : c ≠ 0) (hB : 0 < B)
    (he : (c.natDegree : ℝ) ≤ δ/16*N)
    (hf : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree)
    (hψ : IsUnitaryAddChar ψ) (hw : ∀ x ∈ M, ‖w x‖ ≤ 1)
    (hb : ∀ χ : Poly3 → ℂ, IsUnitaryAddChar χ →
      ‖∑ x ∈ M, χ (x-base)*w x‖ ≤ B * (3:ℝ)^((N:ℝ)*(1-δ))) :
    ‖∑ x ∈ M, (if Squarefree (c*x+d) then (1:ℂ) else 0) * (ψ (x-base)*w x)‖ ≤
      ((B+1)*mass) * (3:ℝ)^((N:ℝ)*(1-δ/16)) := by
  let f (x : Poly3) := c*x+d
  let P := primesFor M f
  have hP : PrimeSet P := primes_ok _ _
  let A := (B+1) * (3:ℝ)^((N:ℝ)*(1-δ/16))
  have expand : (∑ x ∈ M, (if Squarefree (c*x+d) then (1:ℂ) else 0) * (ψ (x-base)*w x)) =
      ∑ S ∈ P.powerset, (-1:ℂ)^S.card * partSum M c d base w ψ ((bundle S)^2) := by
    simp only [partSum,mul_sum]
    rw [sum_comm (s:=P.powerset)]
    apply sum_congr rfl
    intro x hx
    rw [square_filter (f:=f) hx (hf x hx).1.ne_zero,sum_mul]
    apply sum_congr rfl
    intro S _
    simp only [f,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [expand]
  calc
    _ ≤ ∑ S ∈ P.powerset, A * decay (bundle S).natDegree := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro S hS
      rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      have hp := (hP.mono (mem_powerset.mp hS)).monic
      exact interpolate hB he (project hb _ c d (hp.pow 2).ne_zero ψ hψ)
        (part_trivial hc hp hf hψ hw)
    _ = A * ∑ S ∈ P.powerset, decay (bundle S).natDegree := (mul_sum _ _ _).symm
    _ ≤ A * mass := mul_le_mul_of_nonneg_left (total_decay hP) (by unfold A; positivity)
    _ = _ := by unfold A; ring

end Retained
