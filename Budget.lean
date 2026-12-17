module

public import Transfer
public import Sparse

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

theorem cutoff {ε η : ℝ} {l i : ℕ} (hε : 0 < ε) (hη : η*(1+ε) ≤ ε)
    (hl : 0 < l) (hi : (i : ℝ) ≤ η*l) :
    1 ≤ l-i ∧ (i : ℝ) ≤ ε*((l-i : ℕ) : ℝ) := by
  have h := calc
    (i : ℝ)*(1+ε) ≤ η*l*(1+ε) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = η*(1+ε)*l := by ring
    _ ≤ ε*l := mul_le_mul_of_nonneg_right hη (by positivity)
  have hil : i < l := by
    by_contra! h'
    have hh : (l : ℝ) ≤ i := by exact_mod_cast h'
    have h₀ : 0 < (l : ℝ) := by positivity
    nlinarith
  rw [Nat.cast_sub hil.le]
  exact ⟨by omega,by linarith⟩

theorem cost {δ η B : ℝ} {l t : ℕ} (hB : 0 < B) (ht : (t : ℝ) ≤ η*l) :
    (3 : ℝ)^(2*t) * (B * (3 : ℝ)^((l : ℝ)*(1-δ))) ≤
      B * (3 : ℝ)^((1-(δ-2*η))*(l : ℝ)) := by
  rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
  push_cast
  linarith

def GcdSpec (D : Poly3 → Poly3 → ℕ) (S : Finset Poly3) : Prop :=
  ∀ r ∈ S, ∀ s ∈ S, ∃ g : Poly3, g.Monic ∧ g ∣ r ∧ g ∣ s ∧
    (∀ d : Poly3, d ∣ r → d ∣ s → d ∣ g) ∧ D r s = g.natDegree

/-- Quantitative form of the analytic-to-matrix implication for any integer weights. -/
theorem matrix {ε η δ δ₀ B : ℝ} {w : Poly3 → ℤ} (H : PairBound w ε δ₀ B)
    (hε : 0 < ε) (hB : 0 < B) (hη : 0 < η) (hcut : η*(1+ε) ≤ ε)
    (hd : δ ≤ δ₀) (hd1 : δ ≤ 1)
    (n k : ℕ) (hk : k < n) (M S : Finset Poly3)
    (hm : IsMonicDegFinset M n) (hs : IsMonicDegFinset S k)
    (D : Poly3 → Poly3 → ℕ) (hg : GcdSpec D S)
    (σ : ZMod 3) (h : Poly3) (hz : σ = 1 ∨ σ = -1) (hh : h ≠ 0)
    (hmap : ∀ f ∈ M, C σ*f+h ∈ M)
    (ψ : Poly3 → ℂ) (hψ : IsUnitaryAddChar ψ)
    (A : Poly3 → Poly3 → ℂ)
    (ha : ∀ r ∈ S, ∀ s ∈ S,
      (((k : ℝ) - D r s ≤ η*((n-k : ℕ) : ℝ)) → A r s = entry M (C σ) h ψ w n r s) ∧
      (¬ ((k : ℝ) - D r s ≤ η*((n-k : ℕ) : ℝ)) → A r s = 0)) :
    (∀ r ∈ S, ∀ s ∈ S, (k : ℝ) - D r s ≤ η*((n-k : ℕ) : ℝ) →
      ((∃ g : Poly3, g ∣ r ∧ g ∣ s ∧ ¬ g ∣ h) → entry M (C σ) h ψ w n r s = 0) ∧
      ‖entry M (C σ) h ψ w n r s‖ ≤
        B * (3 : ℝ)^((((n-k : ℕ) : ℝ)-((k : ℝ)-D r s))*(1-δ))) ∧
    (∀ v : Poly3 → ℂ, ∑ r ∈ S, ‖∑ s ∈ S, A r s * v s‖ ^ 2 ≤
      (B * (3 : ℝ)^((1-(δ-2*η))*((n-k : ℕ) : ℝ)))^2 * ∑ s ∈ S, ‖v s‖^2) := by
  let l := n-k
  let t := ⌊η*l⌋₊
  have hl : 0 < l := by unfold l; omega
  have info (r : Poly3) (hr : r ∈ S) (s : Poly3) (hs' : s ∈ S)
      (hi : (k : ℝ) - D r s ≤ η*l) :
      Encoded t r s ∧ (D r s ≤ k) ∧
      ‖entry M (C σ) h ψ w n r s‖ ≤ B * (3 : ℝ)^(((l : ℝ)-((k : ℝ)-D r s))*(1-δ)) := by
    obtain ⟨g,hg',gr,gs,gmax,e⟩ := hg r hr s hs'
    have mr := (hs r).mp hr
    have ms := (hs s).mp hs'
    obtain ⟨dg,a,b,ra,sb,ma,mb,cop⟩ := reducePair mr ms hg' gr gs gmax
    rw [e] at hi ⊢
    have hi' : ((k - g.natDegree : ℕ) : ℝ) ≤ η*l := by rwa [Nat.cast_sub dg]
    have ht : k - g.natDegree ≤ t := Nat.le_floor hi'
    refine ⟨padPair mr ms hg' gr gs gmax ht,dg,?_⟩
    obtain ⟨hN,hslope⟩ := cutoff hε hcut hl hi'
    by_cases he : (fiber M r s (C σ) h).Nonempty
    · have hn : k + (k-g.natDegree) + (l-(k-g.natDegree)) = n := by unfold l at *; omega
      obtain ⟨P⟩ := chart_exists hm mr ms hg' ra sb ma mb cop hz hh hn he
      refine (P.bound hm mr ms hmap hψ hn hN hslope H).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      have le : k-g.natDegree ≤ l := by omega
      rw [← Nat.cast_sub dg, ← Nat.cast_sub le]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [entry, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, norm_zero]
      positivity
  constructor
  · intro r hr s hs' hi
    refine ⟨?_,(info r hr s hs' hi).2.2⟩
    rintro ⟨d,dr,ds,dh⟩
    apply Finset.sum_eq_zero
    intro f hf
    exact (dh (compatible ((hs r).mp hr).1 ((hs s).mp hs').1 hf dr ds)).elim
  · intro v
    have ht : (t : ℝ) ≤ η*l := Nat.floor_le (by positivity)
    refine sparse_bound (by positivity) (cost (δ:=δ) hB ht) ?_ v
    intro r hr s hs' hn
    have hi : (k : ℝ) - D r s ≤ η*l := by
      by_contra hnot
      exact hn ((ha r hr s hs').2 hnot)
    obtain ⟨enc,hle,bd⟩ := info r hr s hs' hi
    refine ⟨enc,?_⟩
    rw [(ha r hr s hs').1 hi]
    refine bd.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact sub_le_self _ (sub_nonneg.mpr (by exact_mod_cast hle))

end Retained
