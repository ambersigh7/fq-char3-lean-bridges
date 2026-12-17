module

public import ProgressionBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open Finset UniqueFactorizationMonoid
open scoped Classical

def divisorsSF (h : Poly3) (n : ℕ) : Finset Poly3 :=
  (upto n).filter (fun g => g ∣ h ∧ Squarefree g)

def supportP (h : Poly3) := (normalizedFactors h).toFinset

theorem support_ok (h : Poly3) : PrimeSet (supportP h) := by
  intro p hp
  have hm := Multiset.mem_toFinset.mp hp
  exact ⟨irreducible_of_normalized_factor p hm, normalize_normalized_factor p hm⟩

theorem sf_recover {g : Poly3} (hg : g.Monic) (hs : Squarefree g) : bundle (supportP g) = g := by
  have hd := (squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hs
  rw [bundle,← prod_val,supportP,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hd,
    prod_normalizedFactors_eq hg.ne_zero,hg.normalize_eq_self]

theorem sf_count {h : Poly3} (hh : h ≠ 0) (n : ℕ) :
    (divisorsSF h n).card ≤ 2^(supportP h).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn supportP ?_ ?_
  · intro g hg
    obtain ⟨hu,dv,_⟩ := mem_filter.mp hg
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨ir,norm,dvd⟩ := (mem_normalizedFactors_iff' (mem_upto.mp hu).1.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff' hh).mpr ⟨ir,norm,dvd.trans dv⟩)
  · intro g hg v hv eq
    obtain ⟨gu,_,gs⟩ := mem_filter.mp hg
    obtain ⟨vu,_,vs⟩ := mem_filter.mp hv
    exact (sf_recover (mem_upto.mp gu).1 gs).symm.trans
      ((congrArg bundle eq).trans (sf_recover (mem_upto.mp vu).1 vs))

theorem support_degrees {h : Poly3} (hh : h ≠ 0) {S : Finset Poly3} (hs : S ⊆ supportP h) :
    ∑ p ∈ S, p.natDegree ≤ h.natDegree := by
  have hp := (support_ok h).mono hs
  have cop : (S : Set Poly3).Pairwise (Function.onFun IsCoprime id) := by
    intro p hp' q hq ne
    apply (hp p hp').1.coprime_iff_not_dvd.mpr
    intro hd
    change p ∣ q at hd
    have e := normalize_eq_normalize_iff.mpr
      ⟨hd,(hp p hp').1.dvd_symm (hp q hq).1 hd⟩
    rw [(hp p hp').2,(hp q hq).2] at e
    exact ne e
  have dvd : S.prod id ∣ h := prod_dvd_of_coprime cop
    (fun p hx => dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hs hx)))
  have e := natDegree_le_of_dvd dvd hh
  rw [natDegree_prod S id (fun p h => (hp p h).1.ne_zero)] at e
  exact e

theorem support_card {h : Poly3} (hh : h ≠ 0) (L : ℕ) :
    (supportP h).card ≤ (upto L).card + ((supportP h).filter (fun p => ¬ p.natDegree ≤ L)).card ∧
    ((supportP h).filter (fun p => ¬ p.natDegree ≤ L)).card * L ≤ h.natDegree := by
  let P := supportP h
  constructor
  · have hs : P.filter (fun p => p.natDegree ≤ L) ⊆ upto L := by
      intro p hp
      obtain ⟨hp',d⟩ := mem_filter.mp hp
      have prim := support_ok h p hp'
      have mon := monic_normalize prim.1.ne_zero
      rw [prim.2] at mon
      exact mem_upto.mpr ⟨mon,d⟩
    exact (card_filter_add_card_filter_not (s:=P) (fun p => p.natDegree ≤ L)).symm.trans_le
      (Nat.add_le_add_right (card_le_card hs) _)
  · let S := P.filter fun p => ¬ p.natDegree ≤ L
    calc
      _ = ∑ _ ∈ S, L := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ p ∈ S, p.natDegree := sum_le_sum fun _ hp =>
        le_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
      _ ≤ h.natDegree := support_degrees hh (filter_subset _ _)

/-- Uniform subexponential count for all squarefree monic divisors. -/
theorem sf_subexp {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Poly3) (n : ℕ), h ≠ 0 → h.natDegree ≤ n →
      ((divisorsSF h n).card:ℝ) ≤ K * (3:ℝ)^(ε*n) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  have hε := (div_lt_iff₀ he).mp hL
  refine ⟨(3:ℝ)^(upto L).card,by positivity,?_⟩
  intro h n hh hn
  obtain ⟨h1,h2⟩ := support_card hh L
  let k := ((supportP h).filter (fun p => ¬ p.natDegree ≤ L)).card
  have hk : (k:ℝ)*L ≤ n := by exact_mod_cast h2.trans hn
  have hk' : (k:ℝ) ≤ ε*n := by
    linarith [mul_le_mul_of_nonneg_left hε.le (Nat.cast_nonneg k),mul_le_mul_of_nonneg_left hk he.le]
  calc
    _ ≤ (2:ℝ)^(supportP h).card := by exact_mod_cast sf_count hh n
    _ ≤ (3:ℝ)^(supportP h).card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (3:ℝ)^((upto L).card+k) := pow_le_pow_right₀ (by norm_num) h1
    _ ≤ _ := by
      rw [pow_add,← Real.rpow_natCast (3:ℝ) k]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk')
        (by positivity)

end Retained
