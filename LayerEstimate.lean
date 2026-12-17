module

public import Partition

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

def term (n : ℕ) (μ : Poly3 → ℤ) (z h : Poly3) (ψ : Poly3 → ℂ) (f : Poly3) :=
  ψ (f-X^n) * (μ f:ℂ) * (μ (z*f+h):ℂ)

def block (n : ℕ) (μ : Poly3 → ℤ) (z h : Poly3) (ψ : Poly3 → ℂ) (g : Poly3) :=
  ∑ y ∈ boxSet (n-g.natDegree), indicator (h /ₘ g) y * term n μ z h ψ (g*y)

theorem block_naive {n : ℕ} {μ : Poly3 → ℤ} {z h g : Poly3} {ψ : Poly3 → ℂ}
    (hm : IsPolyMuSpec μ) (hp : IsUnitaryAddChar ψ) (le : g.natDegree ≤ n) :
    ‖block n μ z h ψ g‖ ≤ (3:ℝ)^((n:ℝ)-g.natDegree) := by
  unfold block
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq ?_)
  · intro y _
    unfold indicator
    split
    · rw [one_mul,term,norm_mul,norm_mul,hp.2.2,one_mul]
      exact (mul_le_mul (mu_bdd hm _) (mu_bdd hm _) (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simp
  · rw [sum_const,nsmul_eq_mul,box_card,mul_one,← Nat.cast_sub le,Real.rpow_natCast]
    push_cast
    rfl

theorem reduced_map {n : ℕ} {z h g : Poly3} (hg : g.Monic) (dv : g ∣ h)
    (le : g.natDegree ≤ n) (hz : ∀ f ∈ boxSet n, z*f+h ∈ boxSet n) :
    ∀ y ∈ boxSet (n-g.natDegree), z*y+(h /ₘ g) ∈ boxSet (n-g.natDegree) := by
  intro y hy
  obtain ⟨my,dy⟩ := (box_spec _ _).mp hy
  have e : g*y ∈ boxSet n := (box_spec _ _).mpr ⟨hg.mul my, by
    rw [natDegree_mul hg.ne_zero my.ne_zero,dy,Nat.add_sub_of_le le]⟩
  have yn := quotient_monic ((box_spec n _).mp (hz _ e)) ⟨hg,rfl⟩ le
  rw [show z*(g*y)+h = g*(z*y+(h /ₘ g)) by
    rw [mul_add,reconstruct hg dv]; ring, mul_divByMonic_cancel_left _ hg] at yn
  exact (box_spec _ _).mpr yn

theorem scaled_mu {μ : Poly3 → ℤ} (hm : IsPolyMuSpec μ) (g y : Poly3) :
    (μ (g*y):ℂ) = (μ g:ℂ) * indicator g y * (μ y:ℂ) := by
  rw [mu_mul hm,indicator]
  split <;> simp

theorem block_estimate {B δ : ℝ} {n : ℕ} {μ : Poly3 → ℤ} {σ : ZMod 3}
    {h g : Poly3} {ψ : Poly3 → ℂ}
    (H : CoprimeEstimate B δ) (hb : 0 < B)
    (hm : IsPolyMuSpec μ) (hs : σ = 1 ∨ σ = -1) (hh : h ≠ 0)
    (hz : ∀ f ∈ boxSet n, C σ*f+h ∈ boxSet n) (hp : IsUnitaryAddChar ψ)
    (hg : g.Monic) (dv : g ∣ h) (lt : g.natDegree < n) :
    ‖block n μ (C σ) h ψ g‖ ≤ B * (3:ℝ)^(2*(g.natDegree:ℝ) +
      ((n:ℝ)-g.natDegree)*(1-δ)) := by
  let k := h /ₘ g
  let N := n-g.natDegree
  have hk : g*k = h := reconstruct hg dv
  have nk : k ≠ 0 := fun e => hh (by rw [← hk,e,mul_zero])
  have core := H N (by unfold N; omega) μ hm σ k hs nk (reduced_map hg dv lt.le hz)
  have first := core.good hg (by positivity) 1 0
  have second := first.good hg (by positivity) (C σ) k _ (pullback ψ hp g)
  let phase := ψ (g*X^N-X^n)*(μ g:ℂ)^2
  have phase_bd : ‖phase‖ ≤ 1 := by
    unfold phase
    rw [norm_mul,hp.2.2,one_mul,norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (mu_bdd hm g) 2
  have e : block n μ (C σ) h ψ g =
      phase * ∑ y ∈ boxSet N, ψ (g*(y-X^N)) *
        (indicator g (C σ*y+k) * (indicator g (1*y+0) *
          (indicator k y * signPair μ (C σ) k y))) := by
    rw [block,mul_sum]
    refine sum_congr rfl ?_
    intro y _
    rw [term,show C σ*(g*y)+h = g*(C σ*y+k) by rw [mul_add,hk]; ring,
      scaled_mu hm,scaled_mu hm,show g*y-X^n = (g*X^N-X^n)+g*(y-X^N) by ring,
      hp.2.1,one_mul,add_zero]
    unfold phase signPair k
    ring
  rw [e,norm_mul]
  refine (mul_le_mul phase_bd second (norm_nonneg _) zero_le_one).trans_eq ?_
  rw [one_mul,← Real.rpow_natCast,mul_left_comm ((3:ℝ)^(g.natDegree:ℝ)) B,
    mul_left_comm ((3:ℝ)^(g.natDegree:ℝ)) B,← Real.rpow_add (by norm_num : (0:ℝ)<3),
    ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  unfold N
  rw [Nat.cast_sub lt.le]
  ring_nf

end Retained
