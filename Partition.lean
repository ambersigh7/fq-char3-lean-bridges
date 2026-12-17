module

public import Pointwise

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

theorem reconstruct {g y : Poly3} (hg : g.Monic) (dv : g ∣ y) : g*(y /ₘ g) = y := by
  obtain ⟨w,rfl⟩ := dv
  rw [mul_divByMonic_cancel_left _ hg]

theorem maximal_pair {g x y t : Poly3} (cop : IsCoprime y x) (d1 : t ∣ g*x) (d2 : t ∣ g*y) :
    t ∣ g := by
  obtain ⟨a,b,eq⟩ := cop
  rw [show g = a*(g*y)+b*(g*x) by linear_combination -g*eq]
  exact dvd_add (dvd_mul_of_dvd_right d2 _) (dvd_mul_of_dvd_right d1 _)

theorem gcd_unique {g t f h : Poly3} (hg : g.Monic) (ht : t.Monic)
    (gf : g ∣ f) (gh : g ∣ h) (tf : t ∣ f) (th : t ∣ h)
    (cg : IsCoprime (h /ₘ g) (f /ₘ g)) (ct : IsCoprime (h /ₘ t) (f /ₘ t)) : t = g := by
  have t1 : t ∣ g := maximal_pair cg (by rwa [reconstruct hg gf]) (by rwa [reconstruct hg gh])
  have g1 : g ∣ t := maximal_pair ct (by rwa [reconstruct ht tf]) (by rwa [reconstruct ht th])
  have e := normalize_eq_normalize_iff.mpr ⟨t1,g1⟩
  rwa [hg.normalize_eq_self,ht.normalize_eq_self] at e

def layer (w : Poly3 → ℂ) (h g f : Poly3) : ℂ :=
  if g ∣ f then indicator (h /ₘ g) (f /ₘ g) * w f else 0

theorem split_value {n : ℕ} {f h : Poly3} {w : Poly3 → ℂ}
    (hf : f.Monic ∧ f.natDegree = n) (zero : ¬ Squarefree f → w f = 0) :
    w f = ∑ g ∈ divisorsSF h n, layer w h g f := by
  by_cases sf : Squarefree f
  · obtain ⟨g,x,y,hg,gx,gy,cp⟩ := split_pair (q:=h) hf.1.ne_zero
    have gf : g ∣ f := ⟨x,gx⟩
    have gh : g ∣ h := ⟨y,gy⟩
    have mem : g ∈ divisorsSF h n := by
      have le := natDegree_le_of_dvd gf hf.1.ne_zero
      rw [hf.2] at le
      exact mem_filter.mpr ⟨mem_upto.mpr ⟨hg,le⟩,gh,sf.squarefree_of_dvd gf⟩
    have cg : IsCoprime (h /ₘ g) (f /ₘ g) := by
      rw [gx,gy,mul_divByMonic_cancel_left _ hg,mul_divByMonic_cancel_left _ hg]
      exact cp.symm
    rw [sum_eq_single_of_mem g mem,layer,ite_eq_left gf,indicator,ite_eq_left cg,one_mul]
    intro t ht ne
    obtain ⟨hu,th,_⟩ := mem_filter.mp ht
    unfold layer
    split
    · next tf =>
        have bad : ¬ IsCoprime (h /ₘ t) (f /ₘ t) :=
          fun ct => ne (gcd_unique hg (mem_upto.mp hu).1 gf gh tf th cg ct)
        rw [indicator,ite_eq_right bad,zero_mul]
    · rfl
  · simp [layer,zero sf]

theorem layer_sum {n : ℕ} {h g : Poly3} (w : Poly3 → ℂ) (hg : g.Monic) (le : g.natDegree ≤ n) :
    (∑ f ∈ boxSet n, layer w h g f) =
      ∑ y ∈ boxSet (n-g.natDegree), indicator (h /ₘ g) y * w (g*y) := by
  unfold layer
  rw [← sum_filter]
  symm
  refine sum_bij (fun y _ => g*y) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨my,dy⟩ := (box_spec _ y).mp hy
    exact mem_filter.mpr ⟨(box_spec n _).mpr ⟨hg.mul my,by
      rw [natDegree_mul hg.ne_zero my.ne_zero,dy,Nat.add_sub_of_le le]⟩,dvd_mul_right _ _⟩
  · intro x _ y _ e
    exact mul_left_cancel₀ hg.ne_zero e
  · intro f hf
    obtain ⟨hf',gf⟩ := mem_filter.mp hf
    exact ⟨f /ₘ g,(box_spec _ _).mpr
      (quotient_monic ((box_spec n f).mp hf') ⟨hg,rfl⟩ le),reconstruct hg gf⟩
  · intro y _
    rw [mul_divByMonic_cancel_left _ hg]

theorem partition (n : ℕ) (h : Poly3) (w : Poly3 → ℂ)
    (zero : ∀ f, ¬ Squarefree f → w f = 0) :
    (∑ f ∈ boxSet n, w f) = ∑ g ∈ divisorsSF h n,
      ∑ y ∈ boxSet (n-g.natDegree), indicator (h /ₘ g) y * w (g*y) := by
  calc
    _ = ∑ f ∈ boxSet n, ∑ g ∈ divisorsSF h n, layer w h g f := by
      refine sum_congr rfl (fun f hf => split_value ((box_spec n f).mp hf) (zero f))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro g hg
      obtain ⟨mg,le⟩ := mem_upto.mp (mem_filter.mp hg).1
      exact layer_sum w mg le

end Retained
