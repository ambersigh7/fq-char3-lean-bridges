module

public import DivisorMass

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

def indicator (g y : Poly3) : ℂ := if IsCoprime g y then 1 else 0

def signPair (μ : Poly3 → ℤ) (z h x : Poly3) : ℂ :=
  (μ x:ℂ) * (μ (z*x+h):ℂ)

def CoprimeEstimate (B δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ μ : Poly3 → ℤ, IsPolyMuSpec μ →
    ∀ (σ : ZMod 3) (h : Poly3), (σ = 1 ∨ σ = -1) → h ≠ 0 →
    (∀ f ∈ boxSet n, C σ*f+h ∈ boxSet n) →
    Uniform (boxSet n) (X^n) (fun x => indicator h x * signPair μ (C σ) h x)
      (B*(3:ℝ)^((n:ℝ)*(1-δ)))

def Untrimmed : Prop :=
  ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ M : Finset Poly3, IsMonicDegFinset M n →
      ∀ μ : Poly3 → ℤ, IsPolyMuSpec μ →
      ∀ (σ : ZMod 3) (h : Poly3), (σ = 1 ∨ σ = -1) → h ≠ 0 →
      (∀ f ∈ M, C σ*f+h ∈ M) →
      ∀ ψ : Poly3 → ℂ, IsUnitaryAddChar ψ →
      ‖((3:ℂ)^n)⁻¹ * ∑ f ∈ M, ψ (f-X^n) * (μ f:ℂ) * (μ (C σ*f+h):ℂ)‖ ≤
        B*(3:ℝ)^(-(δ*n))

theorem untrimmed_from_five (H : SmallSlopeMoebiusExpBoundInput) : Untrimmed := by
  obtain ⟨ε,δ,B,he,hd,hb,H⟩ := H
  refine ⟨B,δ,hb,hd,?_⟩
  intro n hn M hm μ hμ σ h hs hh hz ψ hψ
  have ns : C σ ≠ (0:Poly3) := C_ne_zero.mpr (by rcases hs with rfl|rfl <;> simp)
  have H' := H n hn M hm μ hμ 1 0 (C σ) h one_ne_zero ns (by simpa using hh)
    (by simp; positivity) (by simp; positivity)
    (fun x hx => by simpa using (hm _).mp hx)
    (fun x hx => by simpa using (hm _).mp (hz x hx)) ψ hψ.1 hψ.2.1 hψ.2.2
  simpa only [one_mul,add_zero] using H'

theorem untrimmed_from_one : FixedProgressionPelletBoundInput → Untrimmed :=
  fun H => untrimmed_from_five (one_implies_five H)

theorem macro_zero (H : Macroscopic18deBilinearBoundInput) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ CoprimeEstimate B δ := by
  obtain ⟨B,δ,hb,hd,H⟩ := H (1/2) (by norm_num) (by norm_num)
  refine ⟨B,δ,hb,hd,?_⟩
  intro n hn μ hμ σ h hs hh hz ψ hψ
  let w := indicator h
  have hw (f : Poly3) : (IsCoprime f h → w f = 1) ∧ (¬ IsCoprime f h → w f = 0) := by
    unfold w indicator
    exact ⟨fun cp => ite_eq_left cp.symm,fun cp => ite_eq_right (fun e => cp e.symm)⟩
  have h0 : IsMonicDegFinset {1} 0 := by
    rw [← monic_deg_zero_finset_eq_singleton_one _ (box_spec 0)]
    exact box_spec _
  have r := H n 0 0 hn (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]) (boxSet n) {1} {1}
    (box_spec n) h0 h0 μ hμ σ h hs hh hz w hw ψ hψ.1 hψ.2.1 hψ.2.2
  have simple (f : Poly3) : (((({1} : Finset Poly3).filter fun p => f %ₘ p = 0).sum
      (fun p => μ (f /ₘ p)) : ℤ) : ℂ) = (μ f:ℂ) := by
    have eq : ({1} : Finset Poly3).filter (fun p => f %ₘ p = 0) = {1} := by
      ext p
      simp only [mem_filter,mem_singleton]
      exact ⟨And.left,fun e => ⟨e,by rw [e,modByMonic_one]⟩⟩
    rw [eq,sum_singleton,divByMonic_one]
  apply unscale
  simpa only [simple,signPair,w,mul_assoc] using r

theorem indicator_expand {g : Poly3} (hg : g.Monic) (y : Poly3) :
    indicator g y = ∑ r ∈ unitsMod g, if g ∣ y-r then (1:ℂ) else 0 := by
  have hr : y %ₘ g ∈ remainders g.natDegree := by
    rw [mem_rem,← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  unfold indicator
  split
  · next h =>
      have mem : y %ₘ g ∈ unitsMod g := mem_filter.mpr ⟨hr,(rem_coprime g y).mpr h⟩
      rw [sum_eq_single_of_mem _ mem,ite_eq_left ((rem_iff hg hr).mpr rfl)]
      intro r h' ne
      exact ite_eq_right (mt (rem_iff hg (mem_filter.mp h').1).mp (Ne.symm ne))
  · next h =>
      symm
      refine sum_eq_zero ?_
      intro r h'
      obtain ⟨hr',cp⟩ := mem_filter.mp h'
      apply ite_eq_right
      intro dvd
      apply h
      rw [← rem_coprime g y,(rem_iff hg hr').mp dvd]
      exact cp

theorem Uniform.good {S : Finset Poly3} {b g : Poly3} {w : Poly3 → ℂ} {B : ℝ}
    (H : Uniform S b w B) (hg : g.Monic) (hb : 0 ≤ B) (a d : Poly3) :
    Uniform S b (fun x => indicator g (a*x+d)*w x) ((3:ℝ)^g.natDegree*B) := by
  intro ψ hψ
  have e : (∑ x ∈ S, ψ (x-b) * (indicator g (a*x+d)*w x)) =
      ∑ r ∈ unitsMod g, ∑ x ∈ S,
        if g ∣ a*x+(d-r) then ψ (x-b)*w x else 0 := by
    rw [sum_comm (s:=unitsMod g)]
    apply sum_congr rfl
    intro x _
    rw [indicator_expand hg,sum_mul,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← add_sub_assoc]
    split <;> simp
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ => project H g a (d-r) hg.ne_zero ψ hψ)).trans ?_)
  have card : (unitsMod g).card ≤ 3^g.natDegree := by
    rw [← rem_card]
    exact card_le_card (filter_subset _ _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hb

end Retained
