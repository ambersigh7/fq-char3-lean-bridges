module

public import Budget
public import FqChar3ExpChowla.Community.GlueAssembly

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open UniqueFactorizationMonoid
open FqChar3ExpChowla.Community

/-- Supply the otherwise unused Möbius parameter of the mixed interface. -/
theorem mu_exists : ∃ μ : Poly3 → ℤ, IsPolyMuSpec μ := by
  classical
  refine ⟨fun f => if f = 0 then 0 else if Squarefree f then
    (-1 : ℤ)^(normalizedFactors f).card else 0, ?_⟩
  intro f
  exact ⟨fun e => by simp [e],fun e => ⟨fun sf => by simp [e,sf],
    fun sf => by simp [e,sf]⟩⟩

/-- The former seventh assumption follows from the sixth alone. -/
theorem six_implies_seven :
    SmallSlopeLiouvilleExpBoundInput → RetainedMatrixCellAndNormInput := by
  rintro ⟨ε,δ₀,B,hε,hd₀,hB,H⟩
  let δ := min δ₀ 1
  let η := min (ε/(1+ε)) (δ/4)
  have hd : 0 < δ := lt_min hd₀ (by norm_num)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hcut : η*(1+ε) ≤ ε := (le_div_iff₀ (by positivity : (0:ℝ) < 1+ε)).mp (min_le_left _ _)
  have hsav : 0 < δ-2*η := by
    have : η ≤ δ/4 := min_le_right _ _
    linarith
  refine ⟨η,δ,δ-2*η,B,hη,hd,hsav,hB,?_⟩
  intro n k hk
  dsimp only
  intro M S hm hs w hw D hg σ h hz hh hmap ψ h0 hadd hnorm A ha
  have H' : PairBound w ε δ₀ B := by
    obtain ⟨μ,hμ⟩ := mu_exists
    intro N hN a b c d ha hc det da dc ma mc χ hχ
    exact (H N hN (boxSet N) (box_spec N) μ w hμ hw a b c d ha hc det da dc ma mc
      χ hχ.1 hχ.2.1 hχ.2.2).1
  exact matrix H' hε hB hη hcut (min_le_left δ₀ 1) (min_le_right δ₀ 1) n k hk M S
    hm hs D hg σ h hz hh hmap ψ ⟨h0,hadd,hnorm⟩ A ha

theorem task07_implies_task08 (h : Task07Stmt) : Task08Stmt :=
  ⟨complex_schur_and_retained_exponent, almost_orthogonal_gram_and_bessel_bounds,
    six_implies_seven h.2.2⟩

theorem five_tasks_iff :
    CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt ∧ Task06Stmt ∧ Task07Stmt :=
  ⟨fun b => ⟨b.h02,b.h03,b.h05,b.h06,b.h07⟩,
    fun ⟨h2,h3,h5,h6,h7⟩ => CommunityHarvestBundle.ofAnalyticTasks h2 h3 h5 h6 h7
      (task07_implies_task08 h7)⟩

theorem six_inputs_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ NondegenerateLinWanTorusInput ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput ∧
      SmallSlopeMoebiusExpBoundInput ∧ SmallSlopeLiouvilleExpBoundInput :=
  ⟨fun b => ⟨b.fixedProgressionBound,b.nondegenerateLinWanTorus,b.macroscopic18deBound,
    b.fourTermSelbergBound,b.smallSlopeMoebiusBound,b.smallSlopeLiouvilleBound⟩,
    fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1,h2,h3,h4,h5,h6,six_implies_seven h6⟩⟩

end Retained
