module

public import Static

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open Polynomial
open FqChar3ExpChowla
noncomputable section
namespace Retained

open FqChar3ExpChowla.Community

theorem stripped {N : ℕ} {S : Finset Poly3} {a b g r s : Poly3}
    (ha : a ≠ 0) (hg : g.Monic) (ar : a = g*r) (bs : b = g*s)
    (ma : ∀ x ∈ S, (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree) :
    r ≠ 0 ∧ a.natDegree = g.natDegree+r.natDegree ∧
      ∀ x ∈ S, (r*x+s).Monic ∧ (r*x+s).natDegree = N+r.natDegree := by
  have hr : r ≠ 0 := fun h => ha (by rw [ar,h,mul_zero])
  have da : a.natDegree = g.natDegree+r.natDegree := by rw [ar,natDegree_mul hg.ne_zero hr]
  refine ⟨hr,da,?_⟩
  intro x hx
  have p := ma x hx
  rw [da,ar,bs,mul_assoc,← mul_add] at p
  have mr := Monic.of_mul_monic_left hg p.1
  have e := p.2
  rw [natDegree_mul hg.ne_zero mr.ne_zero] at e
  exact ⟨mr,by omega⟩

theorem restore_cost {δ B : ℝ} {g h N : ℕ}
    (hB : 0 < B) (hg : (g:ℝ) ≤ slope δ*N) (hh : (h:ℝ) ≤ slope δ*N) :
    (3:ℝ)^h*((3:ℝ)^g*(B*(3:ℝ)^((N:ℝ)*(1-3*slope δ)))) ≤
      B*(3:ℝ)^((N:ℝ)*(1-slope δ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_natCast (3:ℝ) g,
    mul_left_comm ((3:ℝ)^(g:ℝ)),mul_left_comm ((3:ℝ)^(h:ℝ)),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 3),← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  apply mul_le_mul_of_nonneg_left _ hB.le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Input 1 alone supplies the general small-slope estimate. -/
theorem one_implies_five : FixedProgressionPelletBoundInput → SmallSlopeMoebiusExpBoundInput := by
  intro fixed
  obtain ⟨B,δ,hB,hδ,H⟩ := fixed_normal fixed
  have pos := slope_pos hδ
  refine ⟨slope δ,slope δ,B,pos,pos,hB,?_⟩
  intro N hn S hm μ hμ a b c d ha hc det da dc ma mc ψ h0 hadd hnorm
  obtain ⟨g,r,s,hg,ar,bs,cp⟩ := split_pair (q:=b) ha
  obtain ⟨h,u,v,hh,cu,dv,cq⟩ := split_pair (q:=d) hc
  obtain ⟨hr,dg,mr⟩ := stripped ha hg ar bs ma
  obtain ⟨hu,dh,mu⟩ := stripped hc hh cu dv mc
  rw [dg,Nat.cast_add] at da
  rw [dh,Nat.cast_add] at dc
  have nz : r*v-u*s ≠ 0 := by
    intro e
    apply det
    rw [ar,bs,cu,dv]
    linear_combination g*h*e
  have dr := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) g.natDegree)).trans da
  have du := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) h.natDegree)).trans dc
  have core := primitive_bound H hB hδ hn hm hμ hr hu nz cp cq dr du mr mu
  have z := (core.factor hμ hg (by positivity)).swap
  have bound := (z.factor hμ hh (by positivity)).swap ψ ⟨h0,hadd,hnorm⟩
  have cost := restore_cost hB
    ((le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) r.natDegree)).trans da)
    ((le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) u.natDegree)).trans dc)
  apply rescale
  rw [ar,bs,cu,dv]
  simpa only [μpair,mul_assoc] using bound.trans cost

theorem one_implies_six : FixedProgressionPelletBoundInput → SmallSlopeLiouvilleExpBoundInput :=
  fun h => five_iff_six.mp (one_implies_five h)

theorem one_implies_seven : FixedProgressionPelletBoundInput → RetainedMatrixCellAndNormInput :=
  fun h => six_implies_seven (one_implies_six h)

theorem task02_implies_task06 (h : Task02Stmt) : Task06Stmt :=
  ⟨euclidean_shift_linear_forms,nat_moebius_gcd_stripping,one_implies_five h.2.2⟩

theorem task02_implies_last_three (h : Task02Stmt) : Task06Stmt ∧ Task07Stmt ∧ Task08Stmt :=
  let a := task02_implies_task06 h
  ⟨a,task06_iff_task07.mp a,task06_implies_task08 a⟩

theorem first_four_iff :
    AnalyticCoreInputs ↔ FixedProgressionPelletBoundInput ∧ NondegenerateLinWanTorusInput ∧
      Macroscopic18deBilinearBoundInput ∧ FourTermSelbergSieveBoundInput := by
  rw [first_five_iff]
  exact ⟨fun ⟨a,b,c,d,_⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d,one_implies_five a⟩⟩

theorem three_tasks_iff :
    CommunityHarvestBundle ↔ Task02Stmt ∧ Task03Stmt ∧ Task05Stmt := by
  rw [four_tasks_moebius_iff]
  exact ⟨fun ⟨a,b,c,_⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c,task02_implies_task06 a⟩⟩

end Retained
