import EulerLean.Patch.DifferingReceiverCenteredFields
import EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
import EulerLean.Patch.ActivatedDeepGradientTailsC1
import EulerLean.Patch.CanonicalFourTagPairDynamicsC1
import EulerLean.Patch.MaterialLineQuadrupole

/-! Printed52--54: SAME original receiver parameter paths, with true
first moments before inverse-configuration sampling. No phase rechoice. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualReceiverCenteredPaths
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open NonlinearCenteredUpperComparison DifferingReceiverCenteredFields
open KernelGradient RemoteGradient ReceiverCoefficient MatchedOutgoingPhysicalGradient
open PhysicalNeutralGradientTails ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes
open HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Literal fine-chart row already supplied on the SAME original histories. -/
def ChartRows (q L T : ℝ) (k : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin 2 → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, ∀ h : Fin 2,
    (∀ i, Integrable (fun x : Plane => μ h k i t x • x) volume ∧
      Integrable (fun x : Plane => density (d q L k) 1 (μ h k i t) x • x) volume ∧
      center (density (d q L k) 1 (μ h k i t))=(d q L k)⁻¹ • center (μ h k i t)) ∧
    (actualParameters q L (μ h) k (Φ h) t).1 ∈ smallSaddleBox ∧
    ‖(actualParameters q L (μ h) k (Φ h) t).2.2‖ ≤ 1/16 ∧
    CenteredChart.axesCLM (fun i => center (density (d q L k) 1 (μ h k i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) k (Φ h) t)

/-- True four-centroid sampling, before taking the expanding component. -/
def sampledUpper (q L t : ℝ) (N k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : ℝ → ℝ) : ℝ×ℝ×ℝ :=
  let U := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  let c := SourceRigidResidual.mean (fun i => center (μ k i t))
  SourceShapeProjection.jacobian (actualParameters q L μ k Φ t)
    (CenteredChart.axesCLM (fun i => (tau q L k/d q L k) • (U (center (μ k i t))-U c)))

private theorem actual_sampling {q L T : ℝ} {N k : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin 2 → ℝ → ℝ}
    (hRows : ChartRows q L T k μ Φ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (h : Fin 2) :
    let p := actualParameters q L (μ h) k (Φ h) t
    let c := SourceRigidResidual.mean (fun i => center (μ h k i t))
    (∀ i, FullChartSmooth.inverseConfiguration p i=
      (d q L k)⁻¹ • (center (μ h k i t)-c)) ∧
    SourceShapeProjection.projected p (centeredField q L t N k (μ h))=
      sampledUpper q L t N k (μ h) (Φ h) := by
  dsimp only
  let dR := d q L k
  let b := fun i => center (μ h k i t)
  let y := fun i => center (density dR 1 (μ h k i t))
  let c := SourceRigidResidual.mean b
  let m := SourceRigidResidual.mean y
  let p := actualParameters q L (μ h) k (Φ h) t
  have hAt := hRows t ht h
  have hMom (i : Fin 4) := hAt.1 i
  have hScale (i : Fin 4) : y i=dR⁻¹ • b i := (hMom i).2.2
  have hMean : m=dR⁻¹ • c := by
    dsimp only [m,c,SourceRigidResidual.mean,centroid]
    rw [hScale 0,hScale 1,hScale 2,hScale 3]
    simp only [div_eq_mul_inv,Complex.real_smul]
    ring
  have hRec := OffsetErrors.configuration_reconstruction y
  rw [hAt.2.2.2] at hRec
  have hY (i : Fin 4) : FullChartSmooth.inverseConfiguration p i=dR⁻¹ • (b i-c) := by
    have hi := congrFun hRec i
    change m+FullChartSmooth.inverseConfiguration p i=y i at hi
    rw [hScale i,hMean] at hi
    rw [smul_sub]
    exact eq_sub_of_add_eq' hi
  refine ⟨hY,?_⟩
  have hPoint (i : Fin 4) : c+dR • FullChartSmooth.inverseConfiguration p i=b i := by
    rw [hY,smul_smul,mul_inv_cancel₀ (d_pos q L k).ne',one_smul,add_sub_cancel]
  unfold SourceShapeProjection.projected sampledUpper
  congr 2
  funext i
  change (tau q L k/dR) •
    (HierarchyNormalizedRemoteSplit.upper q L N k strength (μ h) t
      (c+dR • FullChartSmooth.inverseConfiguration p i)-_)=_
  rw [hPoint]

/-- Entire same-stage nonlinear packet and genuine actual centroid samples. -/
def ActualData (Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ v : ℝ) (N k : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ)
    (u : ℝ → VortexState) : Prop :=
  let t := time te (tau q L (k+1)) v
  let P := fun h : Fin 2 => actualParameters q L (μ h) k (Φ h) t
  let cT := SourceRigidResidual.mean (fun i => center (μ 1 k i t))
  let cD := SourceRigidResidual.mean (fun i => center (μ 1 (k+1) i t))
  let r := timeRatio q L k
  let γ := Gamma q L (k+1)/Gamma q L k
  let Q := thirdContraction ((d q L k)⁻¹ • (cT-cD))
    (γ^2 • ReceiverCoefficient.actualMoment u r θ (r*v))
  DifferentData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te N k (μ 1) (μ 0) u θ v ∧
  (∀ h i, FullChartSmooth.inverseConfiguration (P h) i=(d q L k)⁻¹ •
    (center (μ h k i t)-SourceRigidResidual.mean (fun j => center (μ h k j t)))) ∧
  |(sampledUpper q L t N k (μ 1) (Φ 1)).2.1-(sampledUpper q L t N k (μ 0) (Φ 0)).2.1-
    (SourceShapeProjection.projected (P 1) (fun y => Q y)).2.1|/epsilon q L k ≤
    C*(comparisonError q L E K Cp Cg Cgeometry CI CB C₀ te k v+
      quietBudget q L t k*‖P 1-P 0‖)

private theorem actual_projection_at
    {Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te T θ v : ℝ} {N k : ℕ}
    {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin 2 → ℝ → ℝ}
    {u : ℝ → VortexState} (hRows : ChartRows q L T k μ Φ)
    (ht : time te (tau q L (k+1)) v ∈ Icc (0:ℝ) T)
    (hActual : DifferentData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te N k (μ 1) (μ 0) u θ v) :
    ActualData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ v N k μ Φ u := by
  dsimp only [ActualData]
  let t := time te (tau q L (k+1)) v
  have hSample (h : Fin 2) := actual_sampling (N:=N) hRows t ht h
  refine ⟨hActual,fun h => (hSample h).1,?_⟩
  have hBound := hActual.2
    (actualParameters q L (μ 1) k (Φ 1) t) (actualParameters q L (μ 0) k (Φ 0) t)
    (hRows t ht 1).2.1 (hRows t ht 0).2.1 (hRows t ht 1).2.2.1 (hRows t ht 0).2.2.1
  rw [(hSample 1).2,(hSample 0).2] at hBound
  exact hBound

/-- Real deeper material coverage supplies the whole receiver ball, with
its own original clocks. No deep-gradient or impulse envelope is assumed. -/
private theorem covered_deep_on_ball
    {q L B T δ Cgeometry K a b t : ℝ} {N k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hk : k+1 ≤ N) (hT1 : T ≤ 1)
    (p : Parameters q L B N) (u0 : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p u0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p u0 e) (ψ : ℝ)
    (hCover : ActivatedCoverage q L δ Cgeometry K a b N k (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p u0 e ψ))
    (ht : t ∈ Icc a b) (htT : t ∈ Icc (0:ℝ) T)
    (hMacro : ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T (e ψ).vorticity t+(R L j:Plane))
        (δ*R L j) → TriggeredHierarchyFiniteTagDataC1.tag p u0 e ψ j i t y=0)
    (hMargin : 2*d q L k ≤ δ*R L k) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p u0 e ψ
    ∀ x ∈ Metric.closedBall (SourceRigidResidual.mean (fun i => center (μ k i t))) (2*d q L k),
      DeepEstimate q L (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) t N k μ x := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p u0 e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p u0 ψ
  let Z := TransportedCanonicalReference.reference T (e ψ).vorticity t
  let c := SourceRigidResidual.mean (fun i => center (μ k i t))
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT1⟩
  have hkn : k ≤ N := (Nat.le_succ k).trans hk
  obtain ⟨hFlow,_,_,_,_,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p u0 he ψ
  have hNow (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties zero_lt_one
    hFlow (hTr k i) (hProps k hkn i).1 (hProps k hkn i).2.1
      (hProps k hkn i).2.2.1 (hProps k hkn i).2.2.2.1 ht1
  have hc : c ∈ Metric.closedBall (Z+(R L k:Plane)) (δ*R L k) := by
    apply NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i => center (μ k i t))
    intro i
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow i).1 (hNow i).2.1
      (hNow i).2.2.1 (hNow i).2.2.2 (mul_nonneg hδ (R_pos L k).le) (hMacro k hkn i)).2.2
  have hEnv := envelopes_at hK p u0 he ψ hCover ht
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Cgeometry) hK
  intro x hx
  have hxMacro : x ∈ Metric.closedBall (Z+(R L k:Plane)) (2*δ*R L k) := by
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle x c (Z+(R L k:Plane))).trans
      (by linarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hc,hMargin])
  exact deep hq hL hδ hδmax hCI hCB hFlow μ μ₀
    (fun j _ i => hTr j i) (fun j hj i => (hProps j hj i).1)
    (fun j hj i => (hProps j hj i).2.1) (fun j hj i => (hProps j hj i).2.2.1)
    (fun j hj i => (hProps j hj i).2.2.2.1) ht1 Z x hMacro hxMacro
    (fun j hj => (hEnv j hj).2.2.2) (fun j hj => (hEnv j hj).2.2.1)

/-- The unchanged error expressed in receiver time, with no inverse r loss. -/
def receiverError (q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  UpperGradientMaterialMeans.gradientCoefficient K Cp Cg Cgeometry CI CB C₀*
    (1+te/tau q L k+s)^6*UpperGradientMaterialMeans.errorSize q L E s k+
    12288*(2/D q L k)*(C₀*timeRatio q L k+4*s)

/-- Signed actual nonlinear upper remainder at the two actual receiver
charts, relative to the SAME current material-line quadrupole. -/
def nonlinearRemainder (q L te : ℝ) (N k : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ)
    (u : ℝ → VortexState) (θ s : ℝ) : ℝ :=
  let t := time te (tau q L k) s
  (sampledUpper q L t N k (μ 1) (Φ 1)).2.1-(sampledUpper q L t N k (μ 0) (Φ 0)).2.1-
    (SourceShapeProjection.projected (actualParameters q L (μ 1) k (Φ 1) t)
      (fun y => MaterialLineQuadrupole.moving q L te k (μ 1) u θ s y)).2.1

private theorem receiver_at {Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S : ℝ}
    {N k : ℕ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ} {Φ : Fin 2 → ℝ → ℝ}
    {u : ℝ → VortexState}
    (hAt : ∀ v ∈ Icc (0:ℝ) S, ActualData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ v N k μ Φ u)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) (timeRatio q L k*S)) :
    |nonlinearRemainder q L te N k μ Φ u θ s|/epsilon q L k ≤
      C*(receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s+
        quietBudget q L (time te (tau q L k) s) k*
          ‖actualParameters q L (μ 1) k (Φ 1) (time te (tau q L k) s)-
            actualParameters q L (μ 0) k (Φ 0) (time te (tau q L k) s)‖) := by
  have hr := timeRatio_pos q L k
  have hv : s/timeRatio q L k ∈ Icc (0:ℝ) S :=
    ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hs.2)⟩
  have hClock : time te (tau q L (k+1)) (s/timeRatio q L k)=time te (tau q L k) s := by
    dsimp only [time,timeRatio]
    field_simp [(tau_pos q L k).ne', (tau_pos q L (k+1)).ne']
  have hrv : timeRatio q L k*(s/timeRatio q L k)=s := mul_div_cancel₀ _ hr.ne'
  have hBound := (hAt _ hv).2.2
  simpa only [nonlinearRemainder,MaterialLineQuadrupole.moving,comparisonError,receiverError,hClock,hrv] using hBound

def pathCost (q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ) (_N k : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s+
    quietBudget q L (time te (tau q L k) s) k*
      ‖actualParameters q L (μ 1) k (Φ 1) (time te (tau q L k) s)-
        actualParameters q L (μ 0) k (Φ 0) (time te (tau q L k) s)‖

/-- The actual expanding projection is continuous on the closed chart
path; differentiability of the chart is used, not a desired rate oracle. -/
private theorem shape_continuous {S : ℝ} {P : ℝ → FullChartSmooth.Parameters}
    (hP : ContinuousOn P (Icc (0:ℝ) S))
    (hBox : ∀ t ∈ Icc (0:ℝ) S, (P t).1 ∈ smallSaddleBox)
    (hOff : ∀ t ∈ Icc (0:ℝ) S, ‖(P t).2.2‖ ≤ 1/16)
    {H : ℝ → Plane → Plane}
    (hH : ContinuousOn (fun z : ℝ × Plane => H z.1 z.2) (Icc (0:ℝ) S ×ˢ univ)) :
    ContinuousOn (fun t => SourceShapeProjection.projected (P t) (H t)) (Icc (0:ℝ) S) := by
  have hTuple : ContinuousOn (fun t => FullChartSmooth.inverseTuple (P t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseTuple (P t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hP t ht)
  have hConfig : ContinuousOn (fun t => FullChartSmooth.inverseConfiguration (P t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseConfiguration (P t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hP t ht)
  have hEval (i : Fin 4) : ContinuousOn (fun t => H t (FullChartSmooth.inverseConfiguration (P t) i)) (Icc (0:ℝ) S) :=
    hH.comp (continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hConfig)) (fun t ht => ⟨ht,mem_univ _⟩)
  have hAxes : ContinuousOn (fun t => CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (P t) i)))
      (Icc (0:ℝ) S) := CenteredChart.axesCLM.continuous.comp_continuousOn (continuousOn_pi.mpr hEval)
  obtain ⟨Cf,hCf,hSmooth⟩ := SourceShapeProjection.exists_shape_derivative_bound
  have hJ : ContinuousOn (fun t => SourceShapeProjection.jacobian (P t)) (Icc (0:ℝ) S) := by
    intro t ht
    have hFD : ContinuousAt (fderiv ℝ SourceShapeProjection.shapeMap) (FullChartSmooth.inverseTuple (P t)) :=
      (hSmooth (P t) (hBox t ht) (hOff t ht)).1.continuousAt_fderiv (by simp)
    exact hFD.comp_continuousWithinAt (f:=fun s : ℝ => FullChartSmooth.inverseTuple (P s)) (hTuple t ht)
  exact hJ.clm_apply hAxes

/-- Actual upper-field C0 from the original transported tag classes.
The finite Unit-tag primary-API pattern is also used by the private
coarse-phase leaf; no private declaration from it is called or exposed. -/
private theorem upper_spacetime {T : ℝ} (hT : 0 ≤ T) (q L : ℝ) (N n : ℕ)
    {u X Y : ℝ → Plane → Plane} (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j ≤ N, ∀ i, Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (h1 : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume)
    (hTop : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) ⊤ volume) :
    ContinuousOn (fun z : ℝ × Plane => HierarchyNormalizedRemoteSplit.upper q L N n strength μ z.1 z.2)
      (Icc (0:ℝ) T ×ˢ univ) := by
  have hTag (j : ℕ) (hj : j ∈ Finset.Ico (n+1) (N+1)) (i : Fin 4) :
      ContinuousOn (fun z : ℝ × Plane => canonicalVelocity (μ j i z.1) z.2) (Icc (0:ℝ) T ×ˢ univ) := by
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT
      (fun _ => 1) (μ:=fun _ => μ j i) (μ₀:=fun _ => μ₀ j i) hFlow
      (fun _ => hTr j hjN i) (fun _ => h1 j hjN i) (fun _ => hTop j hjN i)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1:ℝ)) (fun _ => μ j i)=μ j i := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hh.1
  exact continuousOn_finsetSum _ (fun j hj => continuousOn_finsetSum _ (fun i (_ : i ∈ Finset.univ) =>
    (hTag j hj i).const_smul (Gamma q L j*strength i)))

private theorem mean_continuous {N j : ℕ} (hj : j ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane))) :
    ContinuousOn (fun t => SourceRigidResidual.mean (fun i => center (μ j i t))) (Icc (0:ℝ) 1) := by
  have hCent (i : Fin 4) : ContinuousOn (fun t => center (μ j i t)) (Icc (0:ℝ) 1) := by
    have hh := (CanonicalCentroidC1.centroid_c1 zero_lt_one hFlow hΩ hΩ1 hΩTop (hTr j i)
      (memLp_one_iff_integrable.mp (hProps j hj i).1) (hProps j hj i).2.2.2.2.1
      (hProps j hj i).2.2.2.2.2).2.1
    exact hh.continuousOn.mono Icc_subset_uIcc
  dsimp only [SourceRigidResidual.mean,Vortex.centroid]
  exact ((((hCent 0).add (hCent 1)).add (hCent 2)).add (hCent 3)).div_const 4

/-- Closed jointC0 of the actual mean-centered field on its original
receiver clock, derived only from the original transported tags. -/
private theorem centered_spacetime {q L te S : ℝ} {N k : ℕ} (hk : k ≤ N)
    (hte : 0 ≤ te) (hEnd : te+tau q L k*S ≤ 1)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane))) :
    ContinuousOn (fun z : ℝ × Plane => centeredField q L (time te (tau q L k) z.1) N k μ z.2)
      (Icc (0:ℝ) S ×ˢ univ) := by
  let f := fun s : ℝ => time te (tau q L k) s
  let c := fun t => SourceRigidResidual.mean (fun i => center (μ k i t))
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) S) (Icc 0 1) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L k).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L k).le)).trans hEnd⟩
  have hc := mean_continuous hk hFlow hΩ hΩ1 hΩTop μ μ₀ hTr hProps
  have hcF : ContinuousOn (fun s => c (f s)) (Icc (0:ℝ) S) := hc.comp hf.continuousOn ht
  have hU := upper_spacetime zero_le_one q L N k hFlow μ μ₀
    (fun j _ i => hTr j i) (fun j hj i => (hProps j hj i).1) (fun j hj i => (hProps j hj i).2.1)
  have hA : ContinuousOn (fun z : ℝ × Plane => (f z.1,c (f z.1)+d q L k • z.2))
      (Icc (0:ℝ) S ×ˢ univ) :=
    (hf.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      ((hcF.comp continuousOn_fst (fun _ hz => hz.1)).add (continuousOn_snd.const_smul (d q L k)))
  have hB : ContinuousOn (fun z : ℝ × Plane => (f z.1,c (f z.1))) (Icc (0:ℝ) S ×ˢ univ) :=
    (hf.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      (hcF.comp continuousOn_fst (fun _ hz => hz.1))
  exact ((hU.comp hA (fun z hz => ⟨ht hz.1,mem_univ _⟩)).sub
    (hU.comp hB (fun z hz => ⟨ht hz.1,mem_univ _⟩))).const_smul (tau q L k/d q L k)

/-- The actual signed material-line tensor varies continuously; the
nonzero pole is a geometric consequence of the retained stage packet. -/
private theorem moving_continuous {q L te U a K C₀ : ℝ} {N k : ℕ}
    (hk : k+1 ≤ N) (hte : 0 ≤ te) (hEnd : te+tau q L k*U ≤ 1)
    {u : ℝ → VortexState} (ha : a < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u) (θ : ℝ)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)))
    (hPole : ∀ s ∈ Icc (0:ℝ) U,
      SourceRigidResidual.mean (fun i => center (μ k i (time te (tau q L k) s)))-
        SourceRigidResidual.mean (fun i => center (μ (k+1) i (time te (tau q L k) s))) ≠ 0) :
    ContinuousOn (MaterialLineQuadrupole.moving q L te k μ u θ) (Icc (0:ℝ) U) := by
  let f := fun s : ℝ => time te (tau q L k) s
  let c := fun j t => SourceRigidResidual.mean (fun i => center (μ j i t))
  let Z := fun s => (d q L k)⁻¹ • (c k (f s)-c (k+1) (f s))
  let γ := Gamma q L (k+1)/Gamma q L k
  let M := fun s => γ^2 • ReceiverCoefficient.actualMoment u (timeRatio q L k) θ s
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) U) (Icc 0 1) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L k).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L k).le)).trans hEnd⟩
  have hC (j : ℕ) (hj : j ≤ N) : ContinuousOn (c j ∘ f) (Icc (0:ℝ) U) :=
    (mean_continuous hj hFlow hΩ hΩ1 hΩTop μ μ₀ hTr hProps).comp hf.continuousOn ht
  have hZ : ContinuousOn Z (Icc (0:ℝ) U) :=
    ((hC k ((Nat.le_succ k).trans hk)).sub (hC (k+1) hk)).const_smul ((d q L k)⁻¹)
  have hZn (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : Z s ≠ 0 :=
    smul_ne_zero (inv_ne_zero (d_pos q L k).ne') (hPole s hs)
  have hM : ContinuousOn M (Icc (0:ℝ) U) :=
    (MaterialLineQuadrupole.moment_continuous ha (timeRatio_pos q L k) hSource θ).const_smul (γ^2)
  have hCoef : ContinuousOn (fun s => -3*Complex.I*star (M s 1+Complex.I*M s Complex.I)) (Icc (0:ℝ) U) :=
    (((hM.clm_apply continuousOn_const).add
      ((hM.clm_apply continuousOn_const).const_mul Complex.I)).star).const_mul (-3*Complex.I)
  have hAnti := KernelGradientCancellation.continuous_antiLinear.comp_continuousOn
    (((hZ.star.inv₀ (fun s hs => star_ne_zero.mpr (hZn s hs))).pow 4).mul hCoef)
  exact hAnti.congr (fun s hs => thirdContraction_eq_antiLinear (hZn s hs) (M s))

/-- Actual original-flow and chart data give genuine remainder C0/L1
before comparison of any honest L1-weighted integral. -/
private theorem integral_on_paths
    {Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S U T a : ℝ} {N k : ℕ}
    (hk : k+1 ≤ N) (hL : 0 < L) (hte : 0 ≤ te) (hT1 : T ≤ 1)
    (hU : 0 ≤ U) (hUS : U ≤ timeRatio q L k*S) (hEnd : te+tau q L k*U ≤ T)
    {u : ℝ → VortexState} (ha : a < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ)
    (hRows : ChartRows q L T k μ Φ)
    (hClosed : ∀ h, ContinuousOn (actualParameters q L (μ h) k (Φ h)) (Icc (0:ℝ) T))
    (hAt : ∀ v ∈ Icc (0:ℝ) S, ActualData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ v N k μ Φ u)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (Ω₀ : Fin 2 → Plane → ℝ)
    (F Y : Fin 2 → ℝ → Plane → Plane) (μ₀ : Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (hFlow : ∀ h, Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω h t)) (F h) (Y h))
    (hΩ : ∀ h, Flow.ExactTransportOn 1 (Ω h) (Ω₀ h) (F h))
    (hΩ1 : ∀ h, MemLp (Ω₀ h) 1 volume) (hΩTop : ∀ h, MemLp (Ω₀ h) ⊤ volume)
    (hTr : ∀ h j i, Flow.ExactTransportOn 1 (μ h j i) (μ₀ h j i) (F h))
    (hProps : ∀ h j, j ≤ N → ∀ i, MemLp (μ₀ h j i) 1 volume ∧ MemLp (μ₀ h j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ h j i y) ∧ (∫ y : Plane, μ₀ h j i y)=1 ∧
      HasCompactSupport (μ₀ h j i) ∧ AEStronglyMeasurable (Function.uncurry (μ h j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane))) :
    let R := nonlinearRemainder q L te N k μ Φ u θ
    let B := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ Φ
    ContinuousOn R (Icc (0:ℝ) U) ∧ IntegrableOn R (Icc 0 U) ∧
    ∀ w : ℝ → ℝ, IntegrableOn w (Icc 0 U) →
      IntegrableOn (fun s => w s*R s) (Icc 0 U) ∧
      IntegrableOn (fun s => |w s| *(|R s|/epsilon q L k)) (Icc 0 U) ∧
      (∫ s in 0..U, |w s| *(|R s|/epsilon q L k)) ≤ C*(∫ s in 0..U, |w s| *B s) := by
  dsimp only
  let f := fun s : ℝ => time te (tau q L k) s
  let P := fun (h : Fin 2) s => actualParameters q L (μ h) k (Φ h) (f s)
  let R := nonlinearRemainder q L te N k μ Φ u θ
  let B := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ Φ
  have hτ := tau_pos q L k
  have hr := timeRatio_pos q L k
  have hε := epsilon_pos hL q k
  have hEnd1 : te+tau q L k*U ≤ 1 := hEnd.trans hT1
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) U) (Icc 0 T) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hPC (h : Fin 2) : ContinuousOn (P h) (Icc (0:ℝ) U) := (hClosed h).comp hf.continuousOn ht
  have hBox (h : Fin 2) (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : (P h s).1 ∈ smallSaddleBox := (hRows _ (ht hs) h).2.1
  have hOff (h : Fin 2) (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : ‖(P h s).2.2‖ ≤ 1/16 := (hRows _ (ht hs) h).2.2.1
  have hField (h : Fin 2) := centered_spacetime ((Nat.le_succ k).trans hk) hte hEnd1
    (hFlow h) (hΩ h) (hΩ1 h) (hΩTop h) (μ h) (μ₀ h) (hTr h) (hProps h)
  have hProj (h : Fin 2) := shape_continuous (H:=fun s y => centeredField q L (f s) N k (μ h) y)
    (hPC h) (hBox h) (hOff h) (hField h)
  have hSample (h : Fin 2) : ContinuousOn
      (fun s => (sampledUpper q L (f s) N k (μ h) (Φ h)).2.1) (Icc (0:ℝ) U) :=
    (hProj h).snd.fst.congr (fun s hs => congrArg (fun z : ℝ×ℝ×ℝ => z.2.1)
      (actual_sampling (N:=N) hRows (f s) (ht hs) h).2.symm)
  have hPole (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) :
      SourceRigidResidual.mean (fun i => center (μ 1 k i (f s)))-
        SourceRigidResidual.mean (fun i => center (μ 1 (k+1) i (f s))) ≠ 0 := by
    have hv : s/timeRatio q L k ∈ Icc (0:ℝ) S :=
      ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hs.2.trans hUS)⟩
    have hClock : time te (tau q L (k+1)) (s/timeRatio q L k)=f s := by
      dsimp only [time,timeRatio,f]
      field_simp [(tau_pos q L k).ne', (tau_pos q L (k+1)).ne']
    have hn := (hAt _ hv).1.1.1
    rw [hClock] at hn
    intro heq
    exact hn (by rw [heq,smul_zero])
  have hQ := moving_continuous hk hte hEnd1 ha hSource θ
    (hFlow 1) (hΩ 1) (hΩ1 1) (hΩTop 1) (μ 1) (μ₀ 1) (hTr 1) (hProps 1) hPole
  have hQField : ContinuousOn (fun z : ℝ × Plane => MaterialLineQuadrupole.moving q L te k (μ 1) u θ z.1 z.2)
      (Icc (0:ℝ) U ×ˢ univ) :=
    (hQ.comp continuousOn_fst (fun _ hz => hz.1)).clm_apply continuousOn_snd
  have hQProj := shape_continuous (H:=fun s y => MaterialLineQuadrupole.moving q L te k (μ 1) u θ s y)
    (hPC 1) (hBox 1) (hOff 1) hQField
  have hRC : ContinuousOn R (Icc (0:ℝ) U) := (hSample 1 |>.sub (hSample 0)).sub hQProj.snd.fst
  have hError : Continuous (fun s => receiverError q L E K Cp Cg Cgeometry CI CB C₀ te k s) := by
    dsimp only [receiverError,UpperGradientMaterialMeans.errorSize]
    fun_prop
  have hQuiet : Continuous (fun s => quietBudget q L (f s) k) := by
    dsimp only [quietBudget,f,time]
    fun_prop
  have hBC : ContinuousOn B (Icc (0:ℝ) U) := hError.continuousOn.add
    (hQuiet.continuousOn.mul ((hPC 1).sub (hPC 0)).norm)
  refine ⟨hRC,hRC.integrableOn_compact isCompact_Icc,?_⟩
  intro w hw
  have hWI : IntegrableOn (fun s => |w s| *(|R s|/epsilon q L k)) (Icc (0:ℝ) U) := by
    simpa only [Real.norm_eq_abs] using IntegrableOn.mul_continuousOn hw.norm (hRC.abs.div_const _) isCompact_Icc
  have hBI : IntegrableOn (fun s => |w s| *B s) (Icc (0:ℝ) U) := by
    simpa only [Real.norm_eq_abs] using IntegrableOn.mul_continuousOn hw.norm hBC isCompact_Icc
  refine ⟨hw.mul_continuousOn hRC isCompact_Icc,hWI,?_⟩
  have hMajor (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : |w s| *(|R s|/epsilon q L k) ≤ C*(|w s| *B s) := by
    exact (mul_le_mul_of_nonneg_left (receiver_at hAt s ⟨hs.1,hs.2.trans hUS⟩) (abs_nonneg (w s))).trans_eq (by dsimp only [B,pathCost]; ring)
  exact (intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hWI)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr (hBI.const_mul C)) hMajor).trans_eq
      (intervalIntegral.integral_const_mul _ _)

/-- Same original trigger/quiet chart paths on an actual covered donor
stage. The quiet and deeper spatial estimates are derived here. -/
private theorem exists_pointwise_constants : ∃ Cproj C : ℝ, 0<Cproj ∧ 0<C ∧
    ∀ {q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg K E a C₀ CquietUpper CquietProj : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (_hk : k+1 ≤ N) (_hT : 0 < T) (_hT1 : T ≤ 1)
    (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L) (_hScale : Real.log 2 ≤ 3*alpha q*L)
    (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64) (_hSmall : 136*h L^beta q < δ)
    (_hta : 0 ≤ ta) (_hsout : 0 ≤ sout) (_hS : 0 < S)
    (_hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (_hK : 16 ≤ K) (_hCp : 0 ≤ Cp) (_hCg : 0 ≤ Cg) (_hE : (eta q L (k+1))^2 ≤ E) (_hE1 : E ≤ 1)
    (_hMargin : 2*d q L k ≤ δ*R L k)
    (p : Parameters q L B N) (u : ℝ → VortexState) (_ha : a < 0)
    (_hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (_he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ θ : ℝ)
    (μQ : ℕ → Fin 4 → ℝ → Plane → ℝ),
    let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let τD := tau q L (k+1)
    let te := time ta τD sout
    let μ := fun h : Fin 2 => if h=0 then μQ else μT
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μT j i t y=0) →
    ActivatedCoverage q L δ Ctail K te (te+τD*S) N k Ω μT →
    NeutralData q L N μQ → UpperData q L δ CquietUpper CquietProj N μQ →
    ∀ Φ : Fin 2 → ℝ → ℝ, ChartRows q L T k μ Φ →
    ∀ v ∈ Icc (0:ℝ) S, ActualData Cproj C q L E K Cp Cg Cgeometry
      (impulseCoefficient Ctail K) (costCoefficient Ctail K) C₀ te θ v N k μ Φ u := by
  obtain ⟨Cproj,C,hCproj,hC,hDifferent⟩ := DifferingReceiverCenteredFields.exists_constants
  refine ⟨Cproj,C,hCproj,hC,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg K E a C₀ CquietUpper CquietProj
    N k hq₀ hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hE1 hMargin
    p u ha hSource e he ψ θ μQ
  dsimp only
  intro hStage hMacro hCover hQuietN hQuietU Φ hRows v hv
  let te := time ta (tau q L (k+1)) sout
  let t := time te (tau q L (k+1)) v
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  have hτ := tau_pos q L (k+1)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτ.le hsout)
  have htT : t ∈ Icc (0:ℝ) T := ⟨add_nonneg hte (mul_nonneg hτ.le hv.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd⟩
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT1⟩
  have htCover : t ∈ Icc te (te+tau q L (k+1)*S) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hv.1),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)⟩
  have hDeep := covered_deep_on_ball hq hL hδ.le hδmax hK hk hT1 p (u 0) he ψ
    hCover htCover htT (hMacro t htT) hMargin
  have hQuiet := quiet hq hL hQuietN hQuietU ((Nat.le_succ k).trans hk) ht1
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Ctail) hK
  have hOld := hDifferent hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
    (by linarith only [hK]) hCp hCg hE hE1 hCI hCB hMargin p u ha hSource he ψ θ μQ
    hStage hMacro v hv hDeep hQuiet
  apply actual_projection_at hRows htT
  simpa only [μ,show (1:Fin 2)≠0 by decide,if_false,if_true] using hOld

/-- Full actual sampled remainder packet, with every closed receiver
prefix and every honest L1 weight. The chart-distance loss is retained. -/
def IntegratedData (Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ S : ℝ) (N k : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ)
    (u : ℝ → VortexState) : Prop :=
  (∀ v ∈ Icc (0:ℝ) S, ActualData Cproj C q L E K Cp Cg Cgeometry CI CB C₀ te θ v N k μ Φ u) ∧
  ∀ U ≥ 0, U ≤ timeRatio q L k*S →
    let R := nonlinearRemainder q L te N k μ Φ u θ
    let B := pathCost q L E K Cp Cg Cgeometry CI CB C₀ te N k μ Φ
    ContinuousOn R (Icc (0:ℝ) U) ∧ IntegrableOn R (Icc 0 U) ∧
    ∀ w : ℝ → ℝ, IntegrableOn w (Icc 0 U) →
      IntegrableOn (fun s => w s*R s) (Icc 0 U) ∧
      IntegrableOn (fun s => |w s| *(|R s|/epsilon q L k)) (Icc 0 U) ∧
      (∫ s in 0..U, |w s| *(|R s|/epsilon q L k)) ≤ C*(∫ s in 0..U, |w s| *B s)

/-- ONE constants choice before all original histories. Existing fine-chart
rows and closed paths are used at the same actual receiver index and lifts;
no desired nonlinear estimate or projection-continuity premise is supplied. -/
theorem exists_constants : ∃ Cproj C : ℝ, 0<Cproj ∧ 0<C ∧
    ∀ {q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg K E a C₀ CquietUpper CquietProj : ℝ}
    {N k : ℕ} {hq₀ : 1 < q} (_hk : k+1 ≤ N) (_hT : 0 < T) (_hT1 : T ≤ 1)
    (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L) (_hScale : Real.log 2 ≤ 3*alpha q*L)
    (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64) (_hSmall : 136*h L^beta q < δ)
    (_hta : 0 ≤ ta) (_hsout : 0 ≤ sout) (_hS : 0 < S)
    (_hEnd : time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T)
    (_hK : 16 ≤ K) (_hCp : 0 ≤ Cp) (_hCg : 0 ≤ Cg) (_hE : (eta q L (k+1))^2 ≤ E) (_hE1 : E ≤ 1)
    (_hMargin : 2*d q L k ≤ δ*R L k)
    (p : Parameters q L B N) (u : ℝ → VortexState) (_ha : a < 0)
    (_hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    (_heQ : QuietHierarchyEulerParameterFamily.TagData eQ)
    (_hPrefix : QuietHierarchyInitialCarrier.PrefixData eQ δ)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (_he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ θ : ℝ),
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let Ω := (e ψ).vorticity
    let τD := tau q L (k+1)
    let te := time ta τD sout
    let μ := fun h : Fin 2 => if h=0 then μQ else μT
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μT u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μT j i t y=0) →
    ActivatedCoverage q L δ Ctail K te (te+τD*S) N k Ω μT →
    NeutralData q L N μQ → UpperData q L δ CquietUpper CquietProj N μQ →
    ∀ Φ : Fin (k+1) → Fin 2 → ℝ → ℝ,
      ChartRows q L T k μ (Φ (Fin.last k)) → ClosedParameterData q L T k μ Φ →
      IntegratedData Cproj C q L E K Cp Cg Cgeometry (impulseCoefficient Ctail K)
        (costCoefficient Ctail K) C₀ te θ S N k μ (Φ (Fin.last k)) u := by
  obtain ⟨Cproj,C,hCproj,hC,hPoint⟩ := exists_pointwise_constants
  refine ⟨Cproj,C,hCproj,hC,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg K E a C₀ CquietUpper CquietProj
    N k hq₀ hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd hK hCp hCg hE hE1 hMargin
    p u ha hSource eQ heQ hPrefix e he ψ θ
  dsimp only
  intro hStage hMacro hCover hQuietN hQuietU Φ hRows hClosed
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let τR := tau q L k
  let τD := tau q L (k+1)
  let te := time ta τD sout
  have hAt := hPoint hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
    hK hCp hCg hE hE1 hMargin p u ha hSource he ψ θ μQ
    hStage hMacro hCover hQuietN hQuietU (Φ (Fin.last k)) hRows
  refine ⟨hAt,?_⟩
  intro U hU hUS
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L (k+1)).le hsout)
  have hEndR : te+τR*U ≤ T := by
    calc
      _ ≤ te+τR*(timeRatio q L k*S) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hUS (tau_pos q L k).le)
      _ = te+τD*S := by dsimp only [timeRatio,τR,τD]; field_simp [(tau_pos q L k).ne']
      _ ≤ T := hEnd
  have hCont (h : Fin 2) : ContinuousOn
      (actualParameters q L (μ h) k (Φ (Fin.last k) h)) (Icc (0:ℝ) T) :=
    (hClosed (Fin.last k)).1 h |>.2
  obtain ⟨hFQ,hΩQ,hQ1,hQTop,_,hTrQ,hPropsQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties heQ hPrefix p
  obtain ⟨hFT,hΩT,hT1',hTTop,_,hTrT,hPropsT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (e ψ).vorticity
  let Ω₀ := fun h : Fin 2 => if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let F := fun h : Fin 2 => if h=0 then (eQ p).flow else (e ψ).flow
  let Y := fun h : Fin 2 => if h=0 then (eQ p).inverseFlow else (e ψ).inverseFlow
  let μ₀ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  apply integral_on_paths hk (L_pos_of_log_eight_le hL) hte hT1 hU hUS hEndR ha hSource μ (Φ (Fin.last k))
    hRows hCont hAt Ω Ω₀ F Y μ₀
  · intro h
    fin_cases h
    · simpa [Ω,F,Y,if_pos rfl] using hFQ
    · simpa [Ω,F,Y,if_neg (by decide : (1:Fin 2)≠0)] using hFT
  · intro h
    fin_cases h
    · simpa [Ω,Ω₀,F,if_pos rfl] using hΩQ
    · simpa [Ω,Ω₀,F,if_neg (by decide : (1:Fin 2)≠0)] using hΩT
  · intro h
    fin_cases h
    · simpa [Ω₀,if_pos rfl] using hQ1
    · simpa [Ω₀,if_neg (by decide : (1:Fin 2)≠0)] using hT1'
  · intro h
    fin_cases h
    · simpa [Ω₀,if_pos rfl] using hQTop
    · simpa [Ω₀,if_neg (by decide : (1:Fin 2)≠0)] using hTTop
  · intro h
    fin_cases h
    · simpa [μ,μ₀,F,if_pos rfl] using hTrQ
    · simpa [μ,μ₀,F,if_neg (by decide : (1:Fin 2)≠0)] using hTrT
  · intro h
    fin_cases h
    · simpa [μ,μ₀,if_pos rfl] using hPropsQ
    · simpa [μ,μ₀,if_neg (by decide : (1:Fin 2)≠0)] using hPropsT

end EulerLean.Patch.ActualReceiverCenteredPaths
