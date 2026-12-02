import EulerLean.Patch.HierarchyUpperPhaseProjectionC1
import EulerLean.Vortex.SourceShapeProjection

/-! Actual upper A/U/V projection and affine remainder, source53–54.
Original current moments, WHOLE mean-ball clearance and OWN neutral impulse/
grouped-cost sums precede the vector projection. No field cap is assumed,
and both physical and normalized frozen query means remain literal. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyUpperShapeProjectionC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyUpperPhaseProjectionC1
open scoped ENNReal Topology

/-- OUTPUT only: actual three-coordinate upper field and affine remainder. -/
def ShapeData (Cshape d τ R M1 M2:ℝ) (U:Plane→Plane) (c:Plane):Prop:=
  let H:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
  let K:=fun z:Plane=>τ • fderiv ℝ U c z
  ∀p:Parameters,p.1∈smallSaddleBox→‖p.2.2‖≤1/16→
    ‖SourceShapeProjection.projected p H‖≤Cshape*M1 ∧
    ‖SourceShapeProjection.projected p H-SourceShapeProjection.projected p K‖≤
      2*Cshape*(d/R)*M2

theorem exists_bound : ∃Cshape:ℝ,0<Cshape ∧ ∃Cphase:ℝ,0<Cphase ∧ ∃Cproj:ℝ,0<Cproj ∧
    ∀ {T q L δ:ℝ},Real.log 8≤L→0≤δ→δ≤1/64→
    ∀{n N:ℕ},n≤N→
    ∀{Ω:ℝ→Plane→ℝ}{X Y:ℝ→Plane→Plane},
    Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y→
    ∀(μ:ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:ℕ→Fin 4→Plane→ℝ),
    (∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)→
    (∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)→
    (∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)→
    (∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)→
    (∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)→
    ∀(t:ℝ),t∈Icc (0:ℝ) T→∀(Z:Plane),
    (∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t y=0)→
    2*Scales.d q L n≤δ*Scales.R L n→
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let R:=Scales.R L n
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
    let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
    let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y • y
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    (∀i,Integrable (fun y:Plane=>μ n i t y • y) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b n i ∧
      b n i∈Metric.closedBall (Z+(R:Plane)) (δ*R)) ∧
    c n∈Metric.closedBall (Z+(R:Plane)) (δ*R) ∧ m=d⁻¹ • c n ∧
    (∀x∈Metric.closedBall (c n) (2*d),
      ContDiffAt ℝ 2 U x ∧ HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2) ∧
    0≤M1 ∧ 0≤M2 ∧ HierarchyUpperMeanAffineC1.TaylorData Cproj d τ R M1 M2 U (c n) ∧
    (∀(tin s:ℝ),SourceNormalizationJetsC1.time tin τ s=t→
      HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m=
        fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n))) ∧
    PhaseData Cphase d τ R M1 M2 U (c n) ∧ ShapeData Cshape d τ R M1 M2 U (c n) :=by
  obtain ⟨Cshape,hCshape,hShape⟩:=SourceShapeProjection.exists_bound
  obtain ⟨Cphase,hCphase,Cproj,hCproj,hUpper⟩:=HierarchyUpperPhaseProjectionC1.exists_bound
  refine ⟨Cshape,hCshape,Cphase,hCphase,Cproj,hCproj,?_⟩
  intro T q L δ hL hδ hδmax n N hnN Ω X Y hflow μ μ0 htr h1 hTop hpos hmass t ht Z hcarrier hSize
  dsimp only
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
  let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  obtain ⟨hMom,hMean,hNormMean,hPhysical,hM1,hM2,hTaylor,hCentered,hPhaseData⟩:=
    hUpper hL hδ hδmax hnN hflow μ μ0 htr h1 hTop hpos hmass t ht Z hcarrier hSize
  refine ⟨hMom,hMean,hNormMean,hPhysical,hM1,hM2,hTaylor,hCentered,hPhaseData,?_⟩
  dsimp only [ShapeData]
  let H:=fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n))
  let K:=fun z:Plane=>τ • fderiv ℝ U (c n) z
  have hRows:=hTaylor.2.2.2.1
  intro p hp hξ
  have hH (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):DifferentiableAt ℝ H z:=
    (hRows z hz).1.differentiableAt
  have hHBound (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ H z‖≤M1:=
    (hRows z hz).2.2.1
  have hAbs:=hShape p p H (0:Plane→Plane) M1 M1 hp hp hξ hξ hH hHBound
    (by simpa only [sub_zero] using hH) (by simpa only [sub_zero] using hHBound)
  have hProjZero:SourceShapeProjection.projected p (0:Plane→Plane)=0:=by
    change SourceShapeProjection.jacobian p (CenteredChart.axesCLM (0:Configuration))=0
    rw [map_zero,map_zero]
  have hAbs':‖SourceShapeProjection.projected p H‖≤Cshape*M1:=by
    simpa only [sub_self,norm_zero,mul_zero,zero_add,hProjZero,sub_zero] using hAbs
  have hQ (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):DifferentiableAt ℝ (H-K) z:=
    (hRows z hz).2.1.differentiableAt
  have hQBound (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (H-K) z‖≤2*(d/R)*M2:=by
    have hnorm:‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hNonneg:0≤(d/R)*M2:=mul_nonneg
      (div_nonneg (Scales.d_pos q L n).le (Scales.R_pos L n).le) hM2
    exact ((hRows z hz).2.2.2.1).trans
      ((mul_le_mul_of_nonneg_left hnorm hNonneg).trans_eq (by ring))
  have hRem:=hShape p p H K M1 (2*(d/R)*M2) hp hp hξ hξ hH hHBound hQ hQBound
  refine ⟨hAbs',?_⟩
  have hRem':‖SourceShapeProjection.projected p H-SourceShapeProjection.projected p K‖≤
      Cshape*(2*(d/R)*M2):=by
    simpa only [sub_self,norm_zero,mul_zero,zero_add] using hRem
  exact hRem'.trans_eq (by ring)

end EulerLean.Patch.HierarchyUpperShapeProjectionC1
