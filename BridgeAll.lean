module

public import Untrimmed
public import SharpEnergy

@[expose] public section

open FqChar3ExpChowla

/-- A restatement with the remaining torus estimate in its reduced form. -/
theorem Retained.reduced_core_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ Orbit.Remaining ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput := by
  rw [Retained.first_four_iff, Orbit.reduced_iff]
