module

public import LiftRow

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

theorem full_mass (L : ℕ) : ∑ p ∈ upto L, decay p.natDegree ≤ mass := by
  have maps : ∀ p ∈ upto L, p.natDegree ∈ range (L+1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (mem_upto.mp hp).2)
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum ?_).trans (geom (L+1))
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq : (upto L).filter (fun p => p.natDegree = i) = boxSet i := by
    ext p
    rw [mem_filter,mem_upto,box_spec i p]
    exact ⟨fun ⟨⟨h,_⟩,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ le⟩,e⟩⟩
  rw [eq]
  refine le_of_eq ?_
  calc
    _ = ∑ _ ∈ boxSet i, decay i := sum_congr rfl (fun p hp =>
      congrArg decay ((box_spec i p).mp hp).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,box_card,Nat.cast_pow,Nat.cast_ofNat,pay_degree]

def ρ (ε δ : ℝ) := min (1/16) (min (ε/32) (δ/16))

theorem rho_pos {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) : 0 < ρ ε δ :=
  lt_min (by norm_num) (lt_min (by positivity) (by positivity))

theorem lift_budget {ε δ B Y : ℝ} {N i e m : ℕ} (hN : 1 ≤ N)
    (he : 0 < ε) (hd : 0 < δ) (hb : 0 < B)
    (hi : (i:ℝ) ≤ ρ ε δ*N) (hc : (e:ℝ) ≤ ρ ε δ*N)
    (small : 2*m < N →
      (i:ℝ)+2*m ≤ ε*((N-2*m : ℕ):ℝ) → (e:ℝ) ≤ ε*((N-2*m : ℕ):ℝ) →
      Y ≤ B*(3:ℝ)^((N:ℝ)-δ*((N:ℝ)-2*m)))
    (large : Y ≤ (3:ℝ)^((N:ℝ)+e-2*m)) :
    Y ≤ ((B+1)*(3:ℝ)^((N:ℝ)*(1-ρ ε δ))) * decay m := by
  unfold decay
  rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  by_cases hm : (m:ℝ) ≤ 4*ρ ε δ*N
  · have np : 0 < (N:ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right
      (show ρ ε δ ≤ 1/16 from min_le_left _ _) np.le
    have h2 := mul_le_mul_of_nonneg_right
      (show ρ ε δ ≤ ε/32 from (min_le_right _ _).trans (min_le_left _ _)) np.le
    have h3 := mul_le_mul_of_nonneg_right
      (show ρ ε δ ≤ δ/16 from (min_le_right _ _).trans (min_le_right _ _)) np.le
    have hl : 2*(m:ℝ) ≤ N/2 := by linarith
    have lt : 2*m < N := by exact_mod_cast (show 2*(m:ℝ) < N by linarith)
    have slope : ε*((N:ℝ)/2) ≤ ε*((N-2*m : ℕ):ℝ) := by
      rw [Nat.cast_sub lt.le,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
    have gain := mul_le_mul_of_nonneg_left hl hd.le
    refine (small lt (by linarith) (by linarith)).trans ?_
    refine mul_le_mul (by linarith : B ≤ B+1) ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · refine large.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      ?_).trans (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ B+1)))
    linarith

theorem divided_trivial {M : Finset Poly3} {a b c d p : Poly3} {ψ : Poly3 → ℂ}
    {w μ : Poly3 → ℤ} {N : ℕ}
    (hc : c ≠ 0) (hp : p.Monic)
    (hf : ∀ x ∈ M, (c*x+d).Monic ∧ (c*x+d).natDegree = N+c.natDegree)
    (hψ : IsUnitaryAddChar ψ) (hw : Bounded w) (hμ : Bounded μ) :
    ‖∑ x ∈ M, divided a b c d w μ ψ N (p^2) x‖ ≤
      (3:ℝ)^((N:ℝ)+c.natDegree-2*p.natDegree) := by
  let z (x : Poly3) := (w (a*x+b):ℂ)*(μ ((c*x+d) /ₘ (p^2)):ℂ)
  have hz : ∀ x ∈ M, ‖z x‖ ≤ 1 := by
    intro x _
    unfold z
    rw [norm_mul]
    exact (mul_le_mul (hw _) (hμ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  simpa only [divided,partSum,z,mul_assoc] using
    (part_trivial (base:=X^N) hc hp hf hψ hz)

end Retained
