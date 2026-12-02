import EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
import EulerLean.Vortex.SourceQuietChartInterior

/-! Strict physical core, variance and macro monitor improvements from the
SAME current concentration and the original triggered material labels.
The smaller polynomial carrier is retained before returning to physical
space. No crossing or continuation conclusion is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedCurrentStrictGeometry
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open ClusterCorrectedTransport SourceNormalizationJetsC1 CanonicalSpatialRescaling
open HierarchyQuietSelectedCurrentConcentrationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- The actual radius monitors are strictly below their original stops,
also at both physical endpoints. All concentration data are retained. -/
theorem on_original_tags
    {q L B δ rn c C Cfr hStar sEnt tin S : ℝ} {N : ℕ} {hq₀ : 1 < q}
    (hδ : 0 < δ) (_hrn : 0 < rn) (hC : 1 ≤ C)
    (htin : 0 ≤ tin) (hS : 0 ≤ S)
    (p : Parameters q L B N) (v : VortexState)
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀
      (TriggeredHierarchyInitialData.initial q L B p v ψ))
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v eT)
    (ψ : ℝ) (n : Fin (N+1))
    (ΩQ : ℝ → Plane → ℝ) (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hEnd : tin+tau q L n*S ≤ 1) (hT : 0 < tin+tau q L n*S) :
    let Ω := fun h : Fin 2 => if h=0 then ΩQ else (eT ψ).vorticity
    let μT := TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
    let μ := fun h : Fin 2 => if h=0 then μQ else μT
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let T := tin+tau q L n*S
    let core := SourceSupportRadiusContinuity.rawRadius (μ₀ n) F (centers (μT n))
    let macroRadius := SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (fun _ t => Z t+(R L n:Plane))
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ →
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ ∧
    ContinuousOn core (Icc (0:ℝ) T) ∧ ContinuousOn macroRadius (Icc (0:ℝ) T) ∧
    ContinuousOn (fun t => ∑ i : Fin 4,variance (μT n i t)) (Icc (0:ℝ) T) ∧
    ∀ t ∈ Icc (0:ℝ) T,
      core t ≤ d q L n*(C*SupportScale.polynomialRadius (eta q L n) (t/tau q L n)) ∧
      core t < d q L n*(rn/2) ∧
      macroRadius t ≤ 3*δ*R L n/4 ∧ macroRadius t < δ*R L n ∧
      (∑ i : Fin 4,variance (μT n i t)) ≤ 4*C*(a q L n)^2 ∧
      (∑ i : Fin 4,variance (μT n i t)) < 8*C*(a q L n)^2 ∧
      |HierarchySourceCurrentWeightedDefectC1.action q L n μT t-1| < 1/32 ∧
      |HierarchySourceCurrentWeightedDefectC1.stable q L n μT t| < 1/32 ∧
      ‖HierarchySourceCurrentWeightedDefectC1.offset q L n μT t‖ < 1/32 := by
  dsimp only
  intro hCurrent
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p v eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let d := Scales.d q L n
  let τ := tau q L n
  let T := tin+τ*S
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μT n)
  have hd : 0 < d := d_pos q L n
  have hτ : 0 < τ := tau_pos q L n
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hT₀ : 0 ≤ T := add_nonneg htin (mul_nonneg hτ.le hS)
  have hTime {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) 1 :=
    ⟨ht.1,ht.2.trans hEnd⟩
  obtain ⟨hFlow,hΩ,h1,hTop,_,hTr,hP,_⟩ :=
    TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hn : (n:ℕ) ≤ N := Nat.le_of_lt_succ n.isLt
  have hReg := CanonicalQuietStopMonitorsC1.properties zero_lt_one hd hFlow hΩ h1 hTop
    (μT n) (μ₀ n) (hTr n) (fun i => (hP n hn i).1) (fun i => (hP n hn i).2.1)
    (fun i => (hP n hn i).2.2.1) (fun i => (hP n hn i).2.2.2.1)
    (fun i => (hP n hn i).2.2.2.2.1) (fun i => (hP n hn i).2.2.2.2.2) (R L n:Plane)
  obtain ⟨hCon,hImprove,hMacro⟩ := hCurrent.2.2.2.2 hT
  have hOne : (1:Fin 2) ≠ 0 := by decide
  simp only [if_neg hOne] at hCon hImprove hMacro
  refine ⟨hCurrent,hReg.2.2.1.mono (Icc_subset_Icc le_rfl hEnd),
    hReg.2.2.2.1.mono (Icc_subset_Icc le_rfl hEnd),
    hReg.2.2.2.2.2.2.2.1.mono (Icc_subset_Icc le_rfl hEnd),?_⟩
  intro t ht
  let s := t/τ
  have hs : s ∈ Icc (0:ℝ) (T/τ) :=
    ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hClock : time 0 τ s=t := by
    dsimp only [time,s]
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hImp := hImprove.2.2.2.1 s hs
  let r := C*SupportScale.polynomialRadius (eta q L n) s
  have hr₀ : 0 ≤ r := by
    dsimp only [r,SupportScale.polynomialRadius]
    exact mul_nonneg hC₀.le (mul_nonneg
      (Real.rpow_nonneg (eta_pos q L n).le _)
      (Real.rpow_nonneg (by linarith only [hs.1] : 0 ≤ 1+s) _))
  have hrHalf : r < rn/2 := hImp.2.2.2.1
  have hMacroCarrier (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 ((eT ψ).vorticity) t+
        (R L n:Plane)) (3*δ*R L n/4) → μT n i t x=0 := (hMacro t ht).2 i |>.1
  have hTopNow (i : Fin 4) : MemLp (μT n i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlow (hTr n i)
      (hP n hn i).2.1 t (hTime ht)).1
  have hCarrier (i : Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (centers (μT n) i t) (d*r) → μT n i t x=0 := by
    apply (SourceCenteredCarrierScalingC1.properties (r:=r) hd (hTopNow i) (hMacroCarrier i)).2.2.2.mpr
    have hNormalized := (hCon.1 s hs i).2.2.2.2.2.2.1
    change ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (density d 1 (μT n i (time 0 τ s)))) r →
        density d 1 (μT n i (time 0 τ s)) x=0 at hNormalized
    simpa only [hClock] using hNormalized
  have hCore := (hReg.2.2.2.2.1 t (hTime ht) (d*r) (mul_nonneg hd.le hr₀)).mpr hCarrier
  have hMacroNonneg : 0 ≤ 3*δ*R L n/4 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (R_pos L n).le) (by norm_num)
  have hMacroRadius := (hReg.2.2.2.2.2.1 t (hTime ht) (3*δ*R L n/4) hMacroNonneg).mpr hMacroCarrier
  have hVar := (hImprove.2.2.2.2 t ht).1
  have hStrictVar : 4*C*(a q L n)^2 < 8*C*(a q L n)^2 := by
    have hPositive := mul_pos hC₀ (sq_pos_of_pos (a_pos q L n))
    linarith only [hPositive]
  have hCoord : time 0 τ s=t := hClock
  refine ⟨hCore,hCore.trans_lt (mul_lt_mul_of_pos_left hrHalf hd),hMacroRadius,
    hMacroRadius.trans_lt ?_,hVar,hVar.trans_lt hStrictVar,?_,?_,?_⟩
  · have hPositive := mul_pos hδ (R_pos L n)
    linarith only [hPositive]
  · have hh : |HierarchySourceCurrentWeightedDefectC1.action q L n μT (time 0 τ s)-1|<1/32 := hImp.1
    simpa only [hCoord] using hh
  · have hh : |HierarchySourceCurrentWeightedDefectC1.stable q L n μT (time 0 τ s)|<1/32 := hImp.2.1
    simpa only [hCoord] using hh
  · have hh : ‖HierarchySourceCurrentWeightedDefectC1.offset q L n μT (time 0 τ s)‖<1/32 := hImp.2.2.1
    simpa only [hCoord] using hh

/-- The expanding comparison and strict non-U improvements yield a true
open chart neighborhood. The existing source-box witness retains the
positive-C branch; cutoff bounds alone do not select it. -/
theorem chart_interior_of_expanding_bound {q L t b hStar : ℝ} {n : ℕ}
    (μT μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hBox : HierarchySourceCurrentWeightedDefectC1.axes q L n μT t ∈ SourceQuietChartClosure.sourceBox)
    (hA : |HierarchySourceCurrentWeightedDefectC1.action q L n μT t-1| < 1/32)
    (hV : |HierarchySourceCurrentWeightedDefectC1.stable q L n μT t| < 1/32)
    (hOffset : ‖HierarchySourceCurrentWeightedDefectC1.offset q L n μT t‖ < 1/32)
    (hQuiet : |HierarchySourceCurrentWeightedDefectC1.unstable q L n μQ t| ≤ b)
    (hDifference : |HierarchySourceCurrentWeightedDefectC1.unstable q L n μT t-
      HierarchySourceCurrentWeightedDefectC1.unstable q L n μQ t| ≤ hStar)
    (hSmall : b+hStar < 1/16) :
    HierarchySourceCurrentWeightedDefectC1.axes q L n μT t ∈
      interior SourceQuietChartClosure.sourceBox := by
  have hTriangle : |HierarchySourceCurrentWeightedDefectC1.unstable q L n μT t| ≤
      |HierarchySourceCurrentWeightedDefectC1.unstable q L n μT t-
        HierarchySourceCurrentWeightedDefectC1.unstable q L n μQ t|+
      |HierarchySourceCurrentWeightedDefectC1.unstable q L n μQ t| := by
    simpa only [sub_zero] using abs_sub_le
      (HierarchySourceCurrentWeightedDefectC1.unstable q L n μT t)
      (HierarchySourceCurrentWeightedDefectC1.unstable q L n μQ t) 0
  have hU : |HierarchySourceCurrentWeightedDefectC1.unstable q L n μT t| < 1/16 :=
    hTriangle.trans_lt ((add_le_add hDifference hQuiet).trans_lt (by linarith only [hSmall]))
  have hCoordinates := SourceQuietChartPaths.coordinates hBox
  apply SourceQuietChartInterior.mem_interior hBox
  · exact hA.trans (by norm_num)
  · rw [←hCoordinates.1]
    exact hU
  · rw [←hCoordinates.2.1]
    exact hV.trans (by norm_num)
  · exact hOffset.trans (by norm_num)

end EulerLean.Patch.SelectedCurrentStrictGeometry
