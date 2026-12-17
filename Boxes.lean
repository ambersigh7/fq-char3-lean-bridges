module

public import FqChar3ExpChowla.Interfaces
public import FqChar3ExpChowla.OperatorNormBessel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

abbrev Box (d : ℕ) := {p : Poly3 // p.Monic ∧ p.natDegree = d}

def code (d : ℕ) : Box d ≃ (Fin d → ZMod 3) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv (ZMod 3) d).toEquiv

def boxSet (d : ℕ) : Finset Poly3 :=
  Finset.univ.image (Subtype.val ∘ (code d).symm)

theorem box_spec (d : ℕ) : IsMonicDegFinset (boxSet d) d := by
  intro p
  simp only [boxSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ((code d).symm v).property
  · intro hp
    exact ⟨code d ⟨p, hp⟩, by simp⟩

theorem box_card (d : ℕ) : (boxSet d).card = 3 ^ d := by
  unfold boxSet
  rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp (code d).symm.injective)]
  simp [ZMod.card]

/-- Reduce a pair using the gcd certificate supplied by the original interface. -/
theorem reducePair {r s g : Poly3} {k : ℕ}
    (hr : r.Monic ∧ r.natDegree = k) (hs : s.Monic ∧ s.natDegree = k)
    (hg : g.Monic) (hgr : g ∣ r) (hgs : g ∣ s)
    (hmax : ∀ d, d ∣ r → d ∣ s → d ∣ g) :
    g.natDegree ≤ k ∧ ∃ a b : Poly3, r = g*a ∧ s = g*b ∧
      (a.Monic ∧ a.natDegree = k - g.natDegree) ∧
      (b.Monic ∧ b.natDegree = k - g.natDegree) ∧ IsCoprime a b := by
  obtain ⟨a, rfl⟩ := hgr
  obtain ⟨b, rfl⟩ := hgs
  have ha := Monic.of_mul_monic_left hg hr.1
  have hb := Monic.of_mul_monic_left hg hs.1
  have da := hr.2
  have db := hs.2
  rw [natDegree_mul hg.ne_zero ha.ne_zero] at da
  rw [natDegree_mul hg.ne_zero hb.ne_zero] at db
  refine ⟨by omega, a, b, rfl, rfl, ⟨ha, by omega⟩, ⟨hb, by omega⟩, ?_⟩
  apply IsRelPrime.isCoprime
  intro d hd he
  have hdg := hmax (g*d) (mul_dvd_mul_left g hd) (mul_dvd_mul_left g he)
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_left hg.ne_zero).mp
  rwa [mul_one]

theorem padPair {r s g : Poly3} {k t : ℕ}
    (hr : r.Monic ∧ r.natDegree = k) (hs : s.Monic ∧ s.natDegree = k)
    (hg : g.Monic) (hgr : g ∣ r) (hgs : g ∣ s)
    (hmax : ∀ d, d ∣ r → d ∣ s → d ∣ g) (ht : k - g.natDegree ≤ t) :
    ∃ p ∈ boxSet t, ∃ q ∈ boxSet t, s*p = r*q := by
  obtain ⟨_,a,b,ra,sb,ha,hb,_⟩ := reducePair hr hs hg hgr hgs hmax
  let z : Poly3 := X ^ (t - (k - g.natDegree))
  have hz : z.Monic := monic_X_pow _
  have dz : z.natDegree = t - (k - g.natDegree) := natDegree_X_pow _
  refine ⟨a*z, (box_spec t _).mpr ⟨ha.1.mul hz, ?_⟩,
    b*z, (box_spec t _).mpr ⟨hb.1.mul hz, ?_⟩, ?_⟩
  · rw [natDegree_mul ha.1.ne_zero hz.ne_zero,ha.2,dz]; omega
  · rw [natDegree_mul hb.1.ne_zero hz.ne_zero,hb.2,dz]; omega
  · rw [ra,sb]; ring

/-- All levels fit in one box. Different levels need not be counted separately. -/
theorem neighbor_card {r : Poly3} {S : Finset Poly3} {t : ℕ}
    (h : ∀ s ∈ S, ∃ p ∈ boxSet t, ∃ q ∈ boxSet t, s*p = r*q) :
    S.card ≤ 3 ^ (2*t) := by
  have sub : S ⊆ ((boxSet t) ×ˢ (boxSet t)).image
      (fun z => (r*z.2) /ₘ z.1) := by
    intro s hs
    obtain ⟨p,hp,q,hq,he⟩ := h s hs
    refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
    change (r*q) /ₘ p = s
    rw [← he, mul_comm, mul_divByMonic_cancel_left _ ((box_spec t p).mp hp).1]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, box_card, two_mul, pow_add]

end Retained
