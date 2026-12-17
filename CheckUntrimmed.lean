import Untrimmed

open FqChar3ExpChowla
open Retained

example : FixedProgressionPelletBoundInput → Untrimmed := untrimmed_from_one
example : Macroscopic18deBilinearBoundInput → Untrimmed := untrimmed_from_three

example (H : Macroscopic18deBilinearBoundInput) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ M : Finset Poly3, IsMonicDegFinset M n →
      ∀ μ : Poly3 → ℤ, IsPolyMuSpec μ →
      ∀ (σ : ZMod 3) (h : Poly3), (σ = 1 ∨ σ = -1) → h ≠ 0 →
      (∀ f ∈ M, Polynomial.C σ*f+h ∈ M) →
      ∀ ψ : Poly3 → ℂ, IsUnitaryAddChar ψ →
      ‖((3:ℂ)^n)⁻¹ * ∑ f ∈ M, ψ (f-Polynomial.X^n) * (μ f:ℂ) *
        (μ (Polynomial.C σ*f+h):ℂ)‖ ≤ B*(3:ℝ)^(-(δ*n)) :=
  untrimmed_from_three H

#print axioms Retained.sf_count
#print axioms Retained.support_degrees
#print axioms Retained.sf_subexp
#print axioms Retained.untrimmed_from_five
#print axioms Retained.untrimmed_from_one
#print axioms Retained.macro_zero
#print axioms Retained.Uniform.good
#print axioms Retained.gcd_unique
#print axioms Retained.split_value
#print axioms Retained.layer_sum
#print axioms Retained.partition
#print axioms Retained.block_naive
#print axioms Retained.reduced_map
#print axioms Retained.block_estimate
#print axioms Retained.layer_budget
#print axioms Retained.shift_degree
#print axioms Retained.remove_coprime
#print axioms Retained.untrimmed_from_three
#print axioms Retained.untrimmed_from_either
