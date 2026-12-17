import BridgeAll
open FqChar3ExpChowla

example : NondegenerateLinWanTorusInput ↔ Orbit.Remaining := Orbit.reduced_iff

example {K : Type} [Field K] [Fintype K] [DecidableEq K] (ψ : AddChar K ℂ)
    (hn : ∃ x, ψ x ≠ 1) (w : K → ℂ) :
    Orbit.energy (Orbit.mix ψ w) ≤ (Fintype.card K:ℝ)^3 * Orbit.energy w :=
  Orbit.energy_bound ψ hn w

#print axioms Orbit.orth
#print axioms Orbit.wave_ac
#print axioms Orbit.first
#print axioms Orbit.inner_pairs
#print axioms Orbit.autocorrelation
#print axioms Orbit.second
#print axioms Orbit.unfold_T
#print axioms Orbit.normalize
#print axioms Orbit.transpose
#print axioms Orbit.real_value
#print axioms Orbit.small_field
#print axioms Orbit.reduced_iff
#print axioms Orbit.common_lift
#print axioms Orbit.integral
#print axioms Orbit.integral_second
#print axioms Orbit.centered_unique
#print axioms Orbit.orbit_certificate
#print axioms Orbit.gram
#print axioms Orbit.energy_identity
#print axioms Orbit.energy_bound
#print axioms Orbit.energy_exact
#print axioms Orbit.sharp
#print axioms Orbit.exceptional

#print axioms Retained.reduced_core_iff
