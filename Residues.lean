module

public import Decompose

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

def remainders (m : ℕ) : Finset Poly3 :=
  (boxSet m).image fun p => p-X^m

theorem rem_card (m : ℕ) : (remainders m).card = 3 ^ m := by
  unfold remainders
  rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),box_card]

theorem mem_rem {m : ℕ} {u : Poly3} :
    u ∈ remainders m ↔ u.degree < m := by
  rw [remainders,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨mp,dp⟩ := (box_spec m p).mp hp
    have d : p.degree = m := by rw [degree_eq_natDegree mp.ne_zero,dp]
    exact (degree_sub_lt_left (d.trans (degree_X_pow m).symm) mp.ne_zero
      (mp.leadingCoeff.trans (monic_X_pow m).leadingCoeff.symm)).trans_eq d
  · intro hu
    refine ⟨X^m+u,(box_spec m _).mpr ⟨monic_X_pow_add hu,?_⟩,by abel⟩
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),natDegree_X_pow]

theorem rem_into {M : Finset Poly3} {N : ℕ} {q u y : Poly3}
    (hm : IsMonicDegFinset M N) (hq : q.Monic) (hle : q.natDegree ≤ N)
    (hu : u ∈ remainders q.natDegree) (hy : y ∈ boxSet (N-q.natDegree)) :
    u + q*y ∈ M := by
  have hd : u.degree < q.degree := by rw [degree_eq_natDegree hq.ne_zero]; exact mem_rem.mp hu
  have h := rebuild hq hd ((box_spec _ _).mp hy)
  rw [Nat.add_sub_of_le hle] at h
  exact (hm _).mpr h

theorem split_box {M : Finset Poly3} {N : ℕ} {q : Poly3}
    (hm : IsMonicDegFinset M N) (hq : q.Monic) (hle : q.natDegree ≤ N)
    (F : Poly3 → ℂ) :
    ∑ x ∈ M, F x = ∑ u ∈ remainders q.natDegree, ∑ y ∈ boxSet (N-q.natDegree), F (u + q*y) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun pair _ => pair.1 + q*pair.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pair hp
    exact rem_into hm hq hle (mem_product.mp hp).1 (mem_product.mp hp).2
  · rintro ⟨u,y⟩ h1 ⟨v,z⟩ h2 he
    have hu := mem_rem.mp (mem_product.mp h1).1
    have hv := mem_rem.mp (mem_product.mp h2).1
    rw [← degree_eq_natDegree hq.ne_zero] at hu hv
    obtain ⟨e1,e2⟩ := div_modByMonic_unique (f:=u+q*y) y u hq ⟨rfl,hu⟩
    obtain ⟨e3,e4⟩ := div_modByMonic_unique (f:=u+q*y) z v hq ⟨he.symm,hv⟩
    exact Prod.ext (e2.symm.trans e4) (e1.symm.trans e3)
  · intro x hx
    refine ⟨(x %ₘ q,x /ₘ q),mem_product.mpr ⟨mem_rem.mpr ?_,(box_spec _ _).mpr ?_⟩,
      modByMonic_add_div _ _⟩
    · rw [← degree_eq_natDegree hq.ne_zero]
      exact degree_modByMonic_lt _ hq
    · exact quotient_monic ((hm _).mp hx) ⟨hq,rfl⟩ hle

end Retained
