import EulerLean.Patch.BootstrapInitialSections

/-! Initial coordinates and the real phase anchor of the chart histories.
Every initial parameter is taken from the single prepared shooting box. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialChart
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1 BootstrapInitialSections
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem prepared_axes {h : Pair q L N hq} {B ψ : ℝ} {v : VortexState} (hp : Prepared h B v ψ)
    (h3 : 3 ≤ q) (mode : Fin 2) {n : ℕ} (hn : n ≤ N) (hm : mode=0 ∨ n<N) :
    ∃ u : ℝ, |u| ≤ B*ReferenceBox.width q L n ∧
      axes q L n (tags h mode) 0 = FullChartSmooth.inverseTuple ((1,u,0),(0,0)) := by
  obtain ⟨p,hp⟩ := hp
  let j : Fin (N+1) := ⟨n,by omega⟩
  let u := p.val j
  let y := FullChartSmooth.inverseTuple ((1,u,0),(0,0))
  let b := (d q L n)⁻¹ • (R L n : Plane)
  have hc (i : Fin 4) : centers h mode n 0 i = QuietHierarchyEulerParameterFamily.centers q L B p (j,i) := by
    rw [centers_zero]
    fin_cases mode
    · exact (hp j i).1
    · change h.initialCenters (1:Fin 2) n i = _
      have hn' := hm.resolve_left (by decide)
      simpa only [TriggeredHierarchyInitialData.centers,if_neg (show (j:ℕ)≠N from hn'.ne)] using (hp j i).2
  have he : (fun i => center (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n i 0))) =
      (fun _ : Fin 4 => b) + FullChartSmooth.pointsCLM y := by
    funext i
    rw [BootstrapFiniteSections.normalized_center h h3 mode n i (by simp)]
    change (d q L n)⁻¹ • centers h mode n 0 i = b+FullChartSmooth.pointsCLM y i
    rw [hc]
    change (d q L n)⁻¹ • ((R L n : Plane)+d q L n • FullChartSmooth.pointsCLM y i) = _
    rw [smul_add,smul_smul,inv_mul_cancel₀ (d_pos q L n).ne',one_smul]
  have hz : CenteredChart.axesCLM (fun _ : Fin 4 => b) = 0 := by
    change (((b-b)/2,(b-b)/2),(b+b-b-b)/2) = 0
    simp
  refine ⟨u,p.property j,?_⟩
  rw [axes,he,map_add,hz,zero_add,CenteredChart.axes_points]

theorem coordinates {h : Pair q L N hq} {mode : Fin 2} {n : ℕ} {u : ℝ}
    (hu : |u| ≤ 1/16) (he : axes q L n (tags h mode) 0 = FullChartSmooth.inverseTuple ((1,u,0),(0,0))) :
    let γ := axes q L n (tags h mode) 0
    let p : FullChartSmooth.Parameters := ((1,u,0),(0,0))
    p ∈ FullChartSmooth.domain ∧
    unstable q L n (tags h mode) 0 = ActualSaddle.U γ.1.1 γ.1.2 ∧
    stable q L n (tags h mode) 0 = ActualSaddle.V γ.1.1 γ.1.2 ∧
    actualParameters q L (tags h mode) n (fun _ => 0) 0 = p ∧
    Complex.arg γ.1.1 - SourceCommonPhasePaths.relativePhase γ.1/2 = 0 := by
  let p : FullChartSmooth.Parameters := ((1,u,0),(0,0))
  have hbox : p.1 ∈ smallSaddleBox := by
    refine ⟨by norm_num,?_,by norm_num⟩
    simpa only [mem_Icc,neg_div] using abs_le.mp hu
  have hc := SourceShapePathRegularity.coordinates_eq p hbox he
  have hB : axes q L n (tags h mode) 0 ∈ SourceQuietChartClosure.sourceBox := ⟨p,hbox,by norm_num [p],he⟩
  have hobs := SourceQuietChartPaths.coordinates hB
  have hξ : (axes q L n (tags h mode) 0).2 = 0 := congrArg Prod.snd he
  refine ⟨⟨smallSaddleBox_subset_inverseSaddleDomain hbox,mem_univ _⟩,hobs.1,hobs.2.1,?_,?_⟩
  · let γ := axes q L n (tags h mode) 0
    change ((Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2),(0,γ.2)) = p
    dsimp only [γ]
    rw [hc.1,hc.2.1,hc.2.2,hξ]
  · rw [he]
    exact SourceCommonPhaseReconstruction.quiet_anchor (by norm_num) hu (by norm_num)

theorem chart {h : Pair q L N hq} {C : Constants} {ψ : ℝ} {v : VortexState}
    (hpos : C.positive) (hp : Prepared h C.BRef v ψ) (h3 : 3 ≤ q)
    (hw : ∀ n, C.BRef*ReferenceBox.width q L n ≤ min (1/16) (2*C.hStar))
    (mode : Fin 2) {n : ℕ} (hn : n ≤ N) (hm : mode=0 ∨ n<N) : ChartBounds C h mode n 0 := by
  obtain ⟨u,hu,he⟩ := prepared_axes hp h3 mode hn hm
  obtain ⟨hsmall,hStar⟩ := le_min_iff.mp (hu.trans (hw n))
  obtain ⟨hdom,hU,hV,hp0,_⟩ := coordinates hsmall he
  have hA := congrArg (fun p : FullChartSmooth.Parameters => p.1.1) hp0
  have hUp := congrArg (fun p : FullChartSmooth.Parameters => p.1.2.1) hp0
  have hVp := congrArg (fun p : FullChartSmooth.Parameters => p.1.2.2) hp0
  have hXp := congrArg (fun p : FullChartSmooth.Parameters => p.2.2) hp0
  change action q L n (tags h mode) 0 = 1 at hA
  change ActualSaddle.U (axes q L n (tags h mode) 0).1.1 (axes q L n (tags h mode) 0).1.2 = u at hUp
  change ActualSaddle.V (axes q L n (tags h mode) 0).1.1 (axes q L n (tags h mode) 0).1.2 = 0 at hVp
  change offset q L n (tags h mode) 0 = 0 at hXp
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,_,hCV,_,hχ,hW,_,_⟩ := hpos
  have hchart : InChart C h mode n 0 := by
    refine ⟨⟨_,hdom,he⟩,hU,hV,?_,?_,?_,?_⟩
    · rwa [hUp]
    · rw [hVp,abs_zero]; exact hd.le
    · change |action q L n (tags h mode) 0-1| ≤ _
      simp [hA,hd.le]
    · change ‖offset q L n (tags h mode) 0‖ ≤ _
      simp [hXp,hd.le]
  refine ⟨hchart,?_,?_,?_,fun _ => ?_,?_,?_⟩
  · rw [hV,hVp,abs_zero]
    positivity [tau_pos q L n,Scales.h_pos L]
  · simp [hA]
  · rw [hXp,norm_zero]
    positivity [Scales.h_pos L,R_pos L n]
  · rwa [hU,hUp]
  · simp
  · simp [hW.le]

end EulerLean.Patch.BootstrapInitialChart
