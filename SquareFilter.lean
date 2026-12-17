module

public import RetainedBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open UniqueFactorizationMonoid Finset
open scoped Classical

def primesFor (M : Finset Poly3) (f : Poly3 → Poly3) : Finset Poly3 :=
  M.biUnion fun x => (normalizedFactors (f x)).toFinset

def PrimeSet (P : Finset Poly3) : Prop :=
  ∀ p ∈ P, Irreducible p ∧ normalize p = p

theorem primes_ok (M : Finset Poly3) (f : Poly3 → Poly3) : PrimeSet (primesFor M f) := by
  intro p hp
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
  have hm := Multiset.mem_toFinset.mp hx
  exact ⟨irreducible_of_normalized_factor p hm,normalize_normalized_factor p hm⟩

theorem PrimeSet.mono {S P : Finset Poly3} (hp : PrimeSet P) (hsub : S ⊆ P) :
    PrimeSet S := fun p h => hp p (hsub h)

def bundle (S : Finset Poly3) : Poly3 := S.prod id

theorem PrimeSet.monic {S : Finset Poly3} (hs : PrimeSet S) : (bundle S).Monic := by
  refine monic_prod_of_monic S id ?_
  intro p hp
  have hm := monic_normalize (hs p hp).1.ne_zero
  rwa [(hs p hp).2] at hm

theorem PrimeSet.recover {S : Finset Poly3} (hs : PrimeSet S) :
    normalizedFactors (bundle S) = S.val := by
  rw [bundle,← prod_val, normalizedFactors_prod_eq _ (fun p hp => (hs p hp).1)]
  exact (Multiset.map_congr rfl (fun p hp => (hs p hp).2 : ∀ p ∈ S.val,
    normalize p = id p)).trans (Multiset.map_id _)

theorem PrimeSet.squares {S : Finset Poly3} (hs : PrimeSet S) (y : Poly3) :
    (∀ p ∈ S, p^2 ∣ y) ↔ (bundle S)^2 ∣ y := by
  constructor
  · intro h
    have cop : (S : Set Poly3).Pairwise (Function.onFun IsCoprime (fun p => p^2)) := by
      intro p hp q hq ne
      apply IsCoprime.pow
      apply (hs p hp).1.coprime_iff_not_dvd.mpr
      intro dvd
      have e := normalize_eq_normalize_iff.mpr ⟨dvd,(hs p hp).1.dvd_symm (hs q hq).1 dvd⟩
      rw [(hs p hp).2,(hs q hq).2] at e
      exact ne e
    have hd := prod_dvd_of_coprime cop h
    rw [prod_pow] at hd
    exact hd
  · intro h p hp
    exact (pow_dvd_pow_of_dvd (dvd_prod_of_mem id hp) 2).trans h

/-- Inclusion-exclusion on the actual polynomial factors of the finite family. -/
theorem square_filter {M : Finset Poly3} {f : Poly3 → Poly3} {x : Poly3}
    (hx : x ∈ M) (hn : f x ≠ 0) :
    (if Squarefree (f x) then (1:ℂ) else 0) =
    ∑ S ∈ (primesFor M f).powerset,
      if (bundle S)^2 ∣ f x then (-1:ℂ)^S.card else 0 := by
  let P := primesFor M f
  let z (p : Poly3) := if p^2 ∣ f x then (-1:ℂ) else 0
  have prod : (∏ p ∈ P, (1 + z p)) = if Squarefree (f x) then (1:ℂ) else 0 := by
    split
    · next h =>
        apply prod_eq_one
        intro p hp
        have bad := (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hn).mp h p
          (primes_ok M f p hp).1
        simp [z,sq,bad]
    · next h =>
        rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hn] at h
        push Not at h
        obtain ⟨p,hp,dv⟩ := h
        obtain ⟨q,hq,assoc⟩ := exists_mem_normalizedFactors_of_dvd hn hp
          ((dvd_mul_right p p).trans dv)
        have hm : q ∈ P := mem_biUnion.mpr ⟨x,hx,Multiset.mem_toFinset.mpr hq⟩
        have dd : q^2 ∣ f x := by
          rw [sq]
          exact (assoc.mul_mul assoc).dvd_iff_dvd_left.mp dv
        exact prod_eq_zero hm (by simp [z,dd])
  rw [← prod, prod_one_add]
  apply sum_congr rfl
  intro S hs
  have H := (primes_ok M f).mono (mem_powerset.mp hs)
  unfold z
  simp only [prod_ite_zero, H.squares, prod_const]

end Retained
