module

public import Boxes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

def fiber (M : Finset Poly3) (r s z h : Poly3) : Finset Poly3 :=
  M.filter fun f => f %ₘ r = 0 ∧ (z*f+h) %ₘ s = 0

theorem mem_fiber {M : Finset Poly3} {r s z h f : Poly3} (hr : r.Monic) (hs : s.Monic) :
    f ∈ fiber M r s z h ↔ f ∈ M ∧ r ∣ f ∧ s ∣ z*f+h := by
  simp only [fiber, Finset.mem_filter, modByMonic_eq_zero_iff_dvd hr,
    modByMonic_eq_zero_iff_dvd hs]

theorem compatible {M : Finset Poly3} {r s z h f d : Poly3} (hr : r.Monic) (hs : s.Monic)
    (hf : f ∈ fiber M r s z h) (hdr : d ∣ r) (hds : d ∣ s) : d ∣ h := by
  obtain ⟨_,h1,h2⟩ := (mem_fiber hr hs).mp hf
  simpa using dvd_sub (hds.trans h2) (dvd_mul_of_dvd_right (hdr.trans h1) z)

theorem common_step {g a b y : Poly3} (hg : g ≠ 0) (hab : IsCoprime a b)
    (hr : g*a ∣ y) (hs : g*b ∣ y) : g*a*b ∣ y := by
  obtain ⟨w, rfl⟩ := hr
  rw [mul_assoc] at hs
  exact mul_dvd_mul_left _ (hab.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg).mp hs))

theorem quotient_monic {p q : Poly3} {n k : ℕ} (hp : p.Monic ∧ p.natDegree = n)
    (hq : q.Monic ∧ q.natDegree = k) (hk : k ≤ n) :
    (p /ₘ q).Monic ∧ (p /ₘ q).natDegree = n - k := by
  constructor
  · rw [Monic.def, leadingCoeff_divByMonic_of_monic hq.1, hp.1.leadingCoeff]
    rw [degree_eq_natDegree hp.1.ne_zero, degree_eq_natDegree hq.1.ne_zero, hp.2,hq.2]
    exact_mod_cast hk
  · rw [natDegree_divByMonic _ hq.1,hp.2,hq.2]

theorem rebuild {u L x : Poly3} {N : ℕ} (hL : L.Monic) (hu : u.degree < L.degree)
    (hx : x.Monic ∧ x.natDegree = N) :
    (u + L*x).Monic ∧ (u + L*x).natDegree = L.natDegree + N := by
  have hp := hL.mul hx.1
  have hd : u.degree < (L*x).degree := by
    refine hu.trans_le ?_
    rw [degree_eq_natDegree hL.ne_zero, degree_eq_natDegree hp.ne_zero,
      natDegree_mul hL.ne_zero hx.1.ne_zero]
    exact_mod_cast Nat.le_add_right L.natDegree x.natDegree
  rw [Monic.def, leadingCoeff_add_of_degree_lt hd, hp.leadingCoeff,
    natDegree_add_eq_right_of_degree_lt hd, natDegree_mul hL.ne_zero hx.1.ne_zero, hx.2]
  exact ⟨rfl,rfl⟩

/-- A single nonempty congruence fiber, including both quotient formulas. -/
structure Chart (M : Finset Poly3) (r s z h : Poly3) (i N : ℕ) where
  L : Poly3
  u : Poly3
  a : Poly3
  b : Poly3
  c : Poly3
  d : Poly3
  step_ne : L ≠ 0
  slopeA : a ≠ 0 ∧ a.natDegree = i
  slopeC : c ≠ 0 ∧ c.natDegree = i
  det : a*d - c*b ≠ 0
  into : ∀ x ∈ boxSet N, u + L*x ∈ fiber M r s z h
  onto : ∀ f ∈ fiber M r s z h, ∃ x ∈ boxSet N, u + L*x = f
  fst : ∀ x, (u + L*x) /ₘ r = a*x+b
  snd : ∀ x, (z*(u + L*x)+h) /ₘ s = c*x+d

theorem chart_exists {M : Finset Poly3} {r s g a b h : Poly3} {σ : ZMod 3} {n k i N : ℕ}
    (hm : IsMonicDegFinset M n)
    (hr : r.Monic ∧ r.natDegree = k) (hs : s.Monic ∧ s.natDegree = k)
    (hg : g.Monic) (ra : r = g*a) (sb : s = g*b)
    (ha : a.Monic ∧ a.natDegree = i) (hb : b.Monic ∧ b.natDegree = i)
    (hab : IsCoprime a b) (hz : σ = 1 ∨ σ = -1) (hh : h ≠ 0)
    (hn : k + i + N = n) (hne : (fiber M r s (C σ) h).Nonempty) :
    Nonempty (Chart M r s (C σ) h i N) := by
  obtain ⟨f₀,hf₀⟩ := hne
  obtain ⟨_,hr₀,hs₀⟩ := (mem_fiber hr.1 hs.1).mp hf₀
  let L := r*b
  have eL : L = s*a := by unfold L; rw [ra,sb]; ring
  have hL : L.Monic := hr.1.mul hb.1
  have dL : L.natDegree = k+i := by
    unfold L; rw [natDegree_mul hr.1.ne_zero hb.1.ne_zero, hr.2,hb.2]
  let u := f₀ %ₘ L
  have hd : L ∣ u - f₀ := dvd_modByMonic_sub _ _
  have hru : r ∣ u := by
    simpa using dvd_add ((show r ∣ L from dvd_mul_right _ _).trans hd) hr₀
  have hsu : s ∣ C σ*u+h := by
    have e : C σ*u+h = C σ*(u-f₀) + (C σ*f₀+h) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ((show s ∣ L by rw [eL]; exact dvd_mul_right _ _).trans hd) _) hs₀
  obtain ⟨m,hm'⟩ := hru
  obtain ⟨p,hp⟩ := hsu
  have first : ∀ x, u + L*x = r*(b*x+m) := by
    intro x; unfold L; rw [hm']; ring
  have second : ∀ x, C σ*(u + L*x)+h = s*(C σ*a*x+p) := by
    intro x; rw [eL]; linear_combination hp
  have nz : σ ≠ 0 := by rcases hz with rfl|rfl <;> simp
  refine ⟨⟨L,u,b,m,C σ*a,p,hL.ne_zero,⟨hb.1.ne_zero,hb.2⟩,
    ⟨mul_ne_zero (C_ne_zero.mpr nz) ha.1.ne_zero, by rw [natDegree_C_mul nz,ha.2]⟩,
    ?_,?_,?_,?_,?_⟩⟩
  · intro bad
    apply hh
    rw [hm',ra,sb] at hp
    linear_combination hp + g*bad
  · intro x hx
    apply (mem_fiber hr.1 hs.1).mpr
    refine ⟨(hm _).mpr ?_,⟨_,first x⟩,⟨_,second x⟩⟩
    have H := rebuild hL (degree_modByMonic_lt f₀ hL) ((box_spec N x).mp hx)
    rwa [dL,hn] at H
  · intro f hf
    obtain ⟨hf',h1,h2⟩ := (mem_fiber hr.1 hs.1).mp hf
    have hs' : s ∣ f - f₀ := by
      have dt := dvd_sub h2 hs₀
      rw [add_sub_add_right_eq_sub, ← mul_sub] at dt
      rcases hz with rfl|rfl
      · simpa using dt
      · rw [map_neg, map_one, neg_one_mul, dvd_neg] at dt
        exact dt
    have dl : L ∣ f - f₀ := by
      unfold L; rw [ra]
      apply common_step hg.ne_zero hab
      · rw [← ra]; exact dvd_sub h1 hr₀
      · rwa [← sb]
    refine ⟨f /ₘ L,(box_spec N _).mpr ?_,?_⟩
    · have dq := quotient_monic ((hm f).mp hf') ⟨hL,dL⟩ (by omega)
      rwa [show n - (k+i) = N by omega] at dq
    · unfold u; rw [← modByMonic_eq_of_dvd_sub hL dl, modByMonic_add_div]
  · intro x; rw [first, mul_divByMonic_cancel_left _ hr.1]
  · intro x; rw [second, mul_divByMonic_cancel_left _ hs.1]

end Retained
