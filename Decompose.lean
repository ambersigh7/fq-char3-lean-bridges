module

public import SieveBridge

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

theorem split_pair {p q : Poly3} (hp : p ≠ 0) :
    ∃ g a b : Poly3, g.Monic ∧ p = g*a ∧ q = g*b ∧ IsCoprime a b := by
  let g := normalize (GCDMonoid.gcd p q)
  have h0 : GCDMonoid.gcd p q ≠ 0 := ne_zero_of_dvd_ne_zero hp (gcd_dvd_left _ _)
  have hg : g.Monic := monic_normalize h0
  have h1 : g ∣ p := normalize_dvd_iff.mpr (gcd_dvd_left _ _)
  have h2 : g ∣ q := normalize_dvd_iff.mpr (gcd_dvd_right _ _)
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨g,a,b,hg,ha,hb,?_⟩
  apply IsRelPrime.isCoprime
  intro d hd he
  have hdg : g*d ∣ g := by
    apply dvd_normalize_iff.mpr
    apply GCDMonoid.dvd_gcd
    · rw [ha]; exact mul_dvd_mul_left _ hd
    · rw [hb]; exact mul_dvd_mul_left _ he
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_left hg.ne_zero).mp
  rwa [mul_one]

theorem square_core (y : Poly3) (hy : y.Monic) :
    ∃ p z : Poly3, p.Monic ∧ z.Monic ∧ Squarefree z ∧ y = p^2*z := by
  by_cases hs : Squarefree y
  · exact ⟨1,y,monic_one,hy,hs,by simp⟩
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hy.ne_zero] at hs
  push Not at hs
  obtain ⟨r,hr,hd⟩ := hs
  obtain ⟨q,hq,assoc⟩ := exists_mem_normalizedFactors_of_dvd hy.ne_zero hr
    ((dvd_mul_right r r).trans hd)
  have hq' : q.Monic := by
    have hm := monic_normalize (ne_zero_of_mem_normalizedFactors hq)
    rwa [normalize_normalized_factor _ hq] at hm
  have dv : q^2 ∣ y := by
    rw [sq]
    exact (assoc.mul_mul assoc).dvd_iff_dvd_left.mp hd
  obtain ⟨z,hz⟩ := dv
  have mz := Monic.of_mul_monic_left (hq'.pow 2) (hz ▸ hy : (q^2*z).Monic)
  have lt : z.natDegree < y.natDegree := by
    have pos := hq'.natDegree_pos_of_not_isUnit (irreducible_of_normalized_factor q hq).not_isUnit
    rw [hz,natDegree_mul (hq'.pow 2).ne_zero mz.ne_zero,natDegree_pow]
    omega
  obtain ⟨p,u,mp,mu,su,eq⟩ := square_core z mz
  exact ⟨q*p,u,hq'.mul mp,mu,su,by rw [hz,eq]; ring⟩
termination_by y.natDegree

theorem maximal_sq {p q z : Poly3} (hp : p.Monic) (hz : Squarefree z)
    (hd : q^2 ∣ p^2*z) : q ∣ p := by
  obtain ⟨g,a,b,hg,ha,hb,cop⟩ := split_pair (q:=q) hp.ne_zero
  rw [ha,hb,mul_pow,mul_pow,mul_assoc] at hd
  have dd : b^2 ∣ a^2*z := (mul_dvd_mul_iff_left (hg.pow 2).ne_zero).mp hd
  have d : b^2 ∣ z := (IsCoprime.pow cop.symm).dvd_of_dvd_mul_left dd
  rw [sq] at d
  rw [ha,hb]
  exact mul_dvd_mul_left _ ((hz b d).dvd)

theorem core_eq {p q z v : Poly3} (hp : p.Monic) (hq : q.Monic)
    (hz : Squarefree z) (hv : Squarefree v) (he : p^2*z = q^2*v) : p = q := by
  have h := normalize_eq_normalize_iff.mpr
    (show p ∣ q ∧ q ∣ p from ⟨maximal_sq hq hv ⟨z,he.symm⟩, maximal_sq hp hz ⟨v,he⟩⟩)
  rwa [hp.normalize_eq_self,hq.normalize_eq_self] at h

theorem sign_strip {μ v : Poly3 → ℤ} (hμ : IsPolyMuSpec μ) (hv : IsPolyLiouvilleSpec v)
    {p z : Poly3} (hp : p.Monic) (hz : z.Monic) (hs : Squarefree z) : v (p^2*z) = μ z := by
  rw [(hv _).2 ((hp.pow 2).mul hz).ne_zero, (hμ z).2 hz.ne_zero |>.1 hs,
    normalizedFactors_mul (hp.pow 2).ne_zero hz.ne_zero,sq,
    normalizedFactors_mul hp.ne_zero hp.ne_zero,Multiset.card_add,Multiset.card_add,
    pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]

def upto (L : ℕ) : Finset Poly3 := (range (L+1)).biUnion boxSet

theorem mem_upto {L : ℕ} {p : Poly3} : p ∈ upto L ↔ p.Monic ∧ p.natDegree ≤ L := by
  simp only [upto,mem_biUnion,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,hpi⟩
    obtain ⟨hp,eq⟩ := (box_spec i _).mp hpi
    exact ⟨hp,eq.symm ▸ hi⟩
  · exact fun ⟨hp,he⟩ => ⟨_,he,(box_spec _ _).mpr ⟨hp,rfl⟩⟩

theorem square_sieve {μ v : Poly3 → ℤ} (hμ : IsPolyMuSpec μ) (hv : IsPolyLiouvilleSpec v)
    {y : Poly3} {L : ℕ} (hy : y.Monic) (dy : y.natDegree = L) :
    (v y : ℂ) = ∑ p ∈ upto L, if p^2 ∣ y then (μ (y /ₘ (p^2)) : ℂ) else 0 := by
  obtain ⟨p,z,hp,hz,hs,eq⟩ := square_core y hy
  have mem : p ∈ upto L := by
    apply mem_upto.mpr
    refine ⟨hp,?_⟩
    rw [← dy,eq,natDegree_mul (hp.pow 2).ne_zero hz.ne_zero,natDegree_pow]
    omega
  rw [sum_eq_single_of_mem p mem]
  · rw [ite_eq_left (show p^2 ∣ y from ⟨z,eq⟩),eq,mul_divByMonic_cancel_left _ (hp.pow 2),
      sign_strip hμ hv hp hz hs]
  · intro q hq ne
    split
    · next dvd =>
        obtain ⟨w,ew⟩ := dvd
        have mq := (mem_upto.mp hq).1
        have mw := Monic.of_mul_monic_left (mq.pow 2) (ew ▸ hy : (q^2*w).Monic)
        have sw : ¬ Squarefree w := fun h => ne (core_eq mq hp h hs (ew.symm.trans eq))
        rw [ew,mul_divByMonic_cancel_left _ (mq.pow 2),(hμ w).2 mw.ne_zero |>.2 sw,Int.cast_zero]
    · rfl

end Retained
