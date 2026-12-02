import EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
import EulerLean.Patch.ActivatedLargerObserverTailBounds
import EulerLean.Patch.CanonicalFourTagPairDynamicsC1

/-! Printed48/53: pay and integrate the actual upper phase contribution
at a strictly larger observing configuration. All physical ages are original. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseUpperPhaseIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedNeutralUpperC1
open ActivatedLargerObserverTailBounds ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

def centeredUpper (q L : ℝ) (N n j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (y : Plane) : Plane :=
  let c := SourceRigidResidual.mean (fun i => center (μ j i t))
  let U := HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  (tau q L n/d q L j) • (U (c+d q L j • y)-U c)

def phaseRate (q L : ℝ) (N n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin 2 → ℝ → ℝ) (t : ℝ) : ℝ :=
  SourcePhaseProjection.projected (actualParameters q L (μ 1) j (Φ 1) t)
    (centeredUpper q L N n j (μ 1) t)-
  SourcePhaseProjection.projected (actualParameters q L (μ 0) j (Φ 0) t)
    (centeredUpper q L N n j (μ 0) t)

/-- The literal native upper column in the coupled phase equation. -/
def nativeRate (q L : ℝ) (N n j : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin 2 → ℝ → ℝ) (t : ℝ) : ℝ :=
  let τ := tau q L j
  let dj := d q L j
  let m := fun h => SourceRigidResidual.mean (fun i => center (CanonicalSpatialRescaling.density dj 1 (μ h j i t)))
  let H := fun h => HierarchyNormalizedRemoteSplit.centered 0 τ dj
    (HierarchyNormalizedRemoteSplit.upper q L N n strength (μ h)) (t/τ) (m h)
  (tau q L n/τ)*(SourcePhaseProjection.projected (actualParameters q L (μ 1) j (Φ 1) t) (H 1)-
    SourcePhaseProjection.projected (actualParameters q L (μ 0) j (Φ 0) t) (H 0))

/-- Both actual histories' signed impulse and both-pair cost prices. -/
def forcing (Cgeometry K s : ℝ) : ℝ :=
  32*(impulseCoefficient Cgeometry K+impulseConstant)*(s+s^2)+
    192*costCoefficient Cgeometry K*(1+s)+192*costConstant

private theorem centered_jet {d τ : ℝ} (hd : 0 < d) (U : Plane → Plane) (c y : Plane)
    (hD : HasFDerivAt U (fderiv ℝ U (c+d • y)) (c+d • y)) :
    HasFDerivAt (fun z : Plane => (τ/d) • (U (c+d • z)-U c))
      (τ • fderiv ℝ U (c+d • y)) y := by
  have hA : HasFDerivAt (fun z : Plane => c+d • z) (d • ContinuousLinearMap.id ℝ Plane) y :=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add c
  have hh := ((hD.comp y hA).sub_const (U c)).const_smul (τ/d)
  convert! hh using 1
  ext z
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']

private theorem projected_zero (p : FullChartSmooth.Parameters) :
    SourcePhaseProjection.projected p (0 : Plane → Plane)=0 := by
  change SourcePhaseProjection.angular (FullChartSmooth.inverseTuple p) (CenteredChart.axesCLM (0:Configuration))=0
  rw [map_zero]
  simp only [SourcePhaseProjection.angular,Prod.fst_zero,Prod.snd_zero,zero_div,Complex.zero_im,add_zero]

private def PhaseCapability (C : ℝ) : Prop :=
    ∀ (p q : FullChartSmooth.Parameters) (H K : Plane → Plane) (M D : ℝ),
      p.1 ∈ smallSaddleBox → q.1 ∈ smallSaddleBox → ‖p.2.2‖ ≤ 1/16 → ‖q.2.2‖ ≤ 1/16 →
      (∀ y ∈ Metric.closedBall (0:Plane) 2, DifferentiableAt ℝ H y) →
      (∀ y ∈ Metric.closedBall (0:Plane) 2, ‖fderiv ℝ H y‖ ≤ M) →
      (∀ y ∈ Metric.closedBall (0:Plane) 2, DifferentiableAt ℝ (H-K) y) →
      (∀ y ∈ Metric.closedBall (0:Plane) 2, ‖fderiv ℝ (H-K) y‖ ≤ D) →
      |SourcePhaseProjection.projected p H-SourcePhaseProjection.projected q K| ≤ C*(M*‖p-q‖+D)

private theorem phase_bound {C : ℝ} (hC : PhaseCapability C)
    {d τ M : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ) (U : Plane → Plane) (c : Plane)
    (hJ : ∀ x ∈ Metric.closedBall c (2*d), HasFDerivAt U (fderiv ℝ U x) x ∧ τ*‖fderiv ℝ U x‖ ≤ M)
    (p : FullChartSmooth.Parameters) (hp : p.1 ∈ smallSaddleBox) (hξ : ‖p.2.2‖ ≤ 1/16) :
    |SourcePhaseProjection.projected p (fun z => (τ/d) • (U (c+d • z)-U c))| ≤ C*M := by
  let H := fun z : Plane => (τ/d) • (U (c+d • z)-U c)
  have hPoint (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : c+d • y ∈ Metric.closedBall c (2*d) := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    have hh : ‖y‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    nlinarith only [mul_le_mul_of_nonneg_left hh hd.le]
  have hD (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) := centered_jet (τ:=τ) hd U c y (hJ _ (hPoint y hy)).1
  have hN (y : Plane) (hy : y ∈ Metric.closedBall (0:Plane) 2) : ‖fderiv ℝ H y‖ ≤ M := by
    rw [(hD y hy).fderiv,norm_smul,Real.norm_of_nonneg hτ]
    exact (hJ _ (hPoint y hy)).2
  have hh := hC p p H 0 M M hp hp hξ hξ
    (fun y hy => (hD y hy).differentiableAt) hN
    (by simpa only [sub_zero] using (fun y hy => (hD y hy).differentiableAt))
    (by simpa only [sub_zero] using hN)
  simpa only [projected_zero,sub_zero,sub_self,norm_zero,mul_zero,zero_add] using hh

private theorem upper_continuous {T : ℝ} (hT : 0 ≤ T) (q L : ℝ) (N n : ℕ)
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

private theorem phase_continuous {S : ℝ} {p : ℝ → FullChartSmooth.Parameters}
    (hp : ContinuousOn p (Icc (0:ℝ) S)) (hBox : ∀ t ∈ Icc (0:ℝ) S, (p t).1 ∈ smallSaddleBox)
    {H : ℝ → Plane → Plane}
    (hH : ContinuousOn (fun z : ℝ × Plane => H z.1 z.2) (Icc (0:ℝ) S ×ˢ univ)) :
    ContinuousOn (fun t => SourcePhaseProjection.projected (p t) (H t)) (Icc (0:ℝ) S) := by
  have hTuple : ContinuousOn (fun t => FullChartSmooth.inverseTuple (p t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseTuple (p t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hp t ht)
  have hConfig : ContinuousOn (fun t => FullChartSmooth.inverseConfiguration (p t)) (Icc (0:ℝ) S) := by
    intro t ht
    exact (FullChartSmooth.contDiffAt_inverseConfiguration (p t)
      ⟨smallSaddleBox_subset_inverseSaddleDomain (hBox t ht),mem_univ _⟩).continuousAt.comp_continuousWithinAt (hp t ht)
  have hEval (i : Fin 4) : ContinuousOn (fun t => H t (FullChartSmooth.inverseConfiguration (p t) i)) (Icc (0:ℝ) S) :=
    hH.comp (continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hConfig)) (fun t ht => ⟨ht,mem_univ _⟩)
  have hAxes : ContinuousOn (fun t => CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i)))
      (Icc (0:ℝ) S) := CenteredChart.axesCLM.continuous.comp_continuousOn (continuousOn_pi.mpr hEval)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      (FullChartSmooth.inverseTuple (p t)).1.1 ≠ 0 ∧ (FullChartSmooth.inverseTuple (p t)).1.2 ≠ 0 := by
    have hθ : |(p t).2.1-(p t).2.1| ≤ Real.pi/8 := by simp only [sub_self,abs_zero]; positivity
    exact LocalChart.physical_nonzero (p t).2.1 _
      (LocalChart.inverseTuple_mem_physicalDomain (p t).2.1 (p t)
        (LocalChart.source_box_mem_parameterDomain (p t).2.1 (p t) (hBox t ht) hθ))
  change ContinuousOn (fun t => (((CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i))).1.1 /
    (FullChartSmooth.inverseTuple (p t)).1.1).im+
    ((CenteredChart.axesCLM (fun i => H t (FullChartSmooth.inverseConfiguration (p t) i))).1.2 /
    (FullChartSmooth.inverseTuple (p t)).1.2).im)/2) _
  exact ((Complex.continuous_im.comp_continuousOn (hAxes.fst.fst.div hTuple.fst.fst (fun t ht => (hz t ht).1))).add
    (Complex.continuous_im.comp_continuousOn (hAxes.fst.snd.div hTuple.fst.snd (fun t ht => (hz t ht).2)))).div_const 2

private theorem history_continuous {q L te S : ℝ} {N n j : ℕ} (hj : j ≤ N)
    (hte : 0 ≤ te) (hEnd : te+tau q L n*S ≤ 1)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)))
    (P : ℝ → FullChartSmooth.Parameters) (hP : ContinuousOn P (Icc (0:ℝ) S))
    (hBox : ∀ s ∈ Icc (0:ℝ) S, (P s).1 ∈ smallSaddleBox) :
    ContinuousOn (fun s => SourcePhaseProjection.projected (P s)
      (centeredUpper q L N n j μ (time te (tau q L n) s))) (Icc (0:ℝ) S) := by
  let f := fun s : ℝ => time te (tau q L n) s
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) S) (Icc 0 1) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have hCent (i : Fin 4) : ContinuousOn (fun t => center (μ j i t)) (Icc (0:ℝ) 1) := by
    have hh := (CanonicalCentroidC1.centroid_c1 zero_lt_one hFlow hΩ hΩ1 hΩTop (hTr j i)
      (memLp_one_iff_integrable.mp (hProps j hj i).1) (hProps j hj i).2.2.2.2.1
      (hProps j hj i).2.2.2.2.2).2.1
    exact hh.continuousOn.mono Icc_subset_uIcc
  let c := fun t => SourceRigidResidual.mean (fun i => center (μ j i t))
  have hc : ContinuousOn c (Icc (0:ℝ) 1) := by
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    exact ((((hCent 0).add (hCent 1)).add (hCent 2)).add (hCent 3)).div_const 4
  have hcF := hc.comp hf.continuousOn ht
  have hU := upper_continuous zero_le_one q L N n hFlow μ μ₀
    (fun j _ i => hTr j i) (fun j hj i => (hProps j hj i).1) (fun j hj i => (hProps j hj i).2.1)
  have hA : ContinuousOn (fun z : ℝ × Plane => (f z.1,c (f z.1)+d q L j • z.2))
      (Icc (0:ℝ) S ×ˢ univ) :=
    (hf.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      ((hcF.comp continuousOn_fst (fun _ hz => hz.1)).add (continuousOn_snd.const_smul (d q L j)))
  have hB : ContinuousOn (fun z : ℝ × Plane => (f z.1,c (f z.1))) (Icc (0:ℝ) S ×ˢ univ) :=
    (hf.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      (hcF.comp continuousOn_fst (fun _ hz => hz.1))
  have hH : ContinuousOn (fun z : ℝ × Plane => centeredUpper q L N n j μ (f z.1) z.2)
      (Icc (0:ℝ) S ×ˢ univ) :=
    ((hU.comp hA (fun z hz => ⟨ht hz.1,mem_univ _⟩)).sub
      (hU.comp hB (fun z hz => ⟨ht hz.1,mem_univ _⟩))).const_smul (tau q L n/d q L j)
  exact phase_continuous hP hBox hH

private theorem phase_smul (p : FullChartSmooth.Parameters) (a : ℝ) (H : Plane → Plane) :
    SourcePhaseProjection.projected p (a • H)=a*SourcePhaseProjection.projected p H := by
  unfold SourcePhaseProjection.projected
  rw [show (fun i => (a • H) (FullChartSmooth.inverseConfiguration p i))=
    a • (fun i => H (FullChartSmooth.inverseConfiguration p i)) from rfl,map_smul]
  exact SourcePhaseProjection.angular_smul _ _ _

private theorem phase_from_weight {C q L δ t : ℝ} {N n j : ℕ} (hC : PhaseCapability C)
    (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hjn : j ≤ n) (hjN : j ≤ N)
    {Ω : ℝ → Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hFlow : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) X)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)))
    (ht : t ∈ Icc (0:ℝ) 1) (Z : Plane)
    (hMacro : ∀ k ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(R L k:Plane)) (δ*R L k) → μ k i t y=0)
    (hSize : 2*d q L j ≤ δ*R L j) (p : FullChartSmooth.Parameters)
    (hp : p.1 ∈ smallSaddleBox) (hξ : ‖p.2.2‖ ≤ 1/16) :
    let m := SourceRigidResidual.mean (fun i => center (CanonicalSpatialRescaling.density (d q L j) 1 (μ j i t)))
    SourcePhaseProjection.projected p (centeredUpper q L N n j μ t)=
      (tau q L n/tau q L j)*SourcePhaseProjection.projected p
        (HierarchyNormalizedRemoteSplit.centered 0 (tau q L j) (d q L j)
          (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) (t/tau q L j) m) ∧
    |SourcePhaseProjection.projected p (centeredUpper q L N n j μ t)| ≤ C*tailWeight q L t N n μ := by
  let c := SourceRigidResidual.mean (fun i => center (μ j i t))
  have hNow (i : Fin 4) := IntervalClusterEnergy.transported_patch_properties zero_lt_one hFlow (hTr j i)
    (hProps j hjN i).1 (hProps j hjN i).2.1 (hProps j hjN i).2.2.1 (hProps j hjN i).2.2.2.1 ht
  have hCenter (i : Fin 4) : center (μ j i t) ∈ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) :=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow i).1 (hNow i).2.1
      (hNow i).2.2.1 (hNow i).2.2.2 (mul_nonneg hδ (R_pos L j).le) (hMacro j hjN i)).2.2
  have hMean : c ∈ Metric.closedBall (Z+(R L j:Plane)) (δ*R L j) :=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i : Fin 4 => center (μ j i t)) hCenter
  have hScaled (i : Fin 4) : center (CanonicalSpatialRescaling.density (d q L j) 1 (μ j i t))=
      (d q L j)⁻¹ • center (μ j i t) :=
    (SourceProbabilityMoments.centroid (d_pos q L j) (hNow i).2.1 (hMacro j hjN i)).2.2
  have hNormMean : SourceRigidResidual.mean (fun i => center (CanonicalSpatialRescaling.density (d q L j) 1 (μ j i t)))=
      (d q L j)⁻¹ • c := by
    simp_rw [hScaled]
    simp only [c,SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
    ring
  have hTime : time 0 (tau q L j) (t/tau q L j)=t := by
    dsimp only [time]
    rw [zero_add,mul_div_cancel₀ _ (tau_pos q L j).ne']
  have hEq : centeredUpper q L N n j μ t=
      (tau q L n/tau q L j) • HierarchyNormalizedRemoteSplit.centered 0 (tau q L j) (d q L j)
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) (t/tau q L j)
        (SourceRigidResidual.mean (fun i => center (CanonicalSpatialRescaling.density (d q L j) 1 (μ j i t)))) := by
    funext y
    simp only [centeredUpper,Pi.smul_apply,HierarchyNormalizedRemoteSplit.centered,hTime,hNormMean,
      smul_smul,mul_inv_cancel₀ (d_pos q L j).ne',one_smul]
    change (tau q L n/d q L j) • (_-_)=(tau q L n/tau q L j*(tau q L j/d q L j)) • (_-_)
    congr 1
    field_simp [(tau_pos q L j).ne',(d_pos q L j).ne']
  refine ⟨by rw [hEq,phase_smul],?_⟩
  apply phase_bound hC (d_pos q L j) (tau_pos q L n).le
    (HierarchyNormalizedRemoteSplit.upper q L N n strength μ t) c _ p hp hξ
  intro x hx
  have hxMacro : x ∈ Metric.closedBall (Z+(R L j:Plane)) (2*δ*R L j) := by
    apply Metric.mem_closedBall.mpr
    have hdist := dist_triangle x c (Z+(R L j:Plane))
    exact hdist.trans (by nlinarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hMean,hSize])
  obtain ⟨hSpatial,_,_,_,hD,_⟩ := HierarchyUpperNeutralNormalizedC1.bounds hL hδ hδmax hjn hFlow μ μ₀
    (fun k _ i => hTr k i) (fun k hk i => (hProps k hk i).1) (fun k hk i => (hProps k hk i).2.1)
    (fun k hk i => (hProps k hk i).2.2.1) (fun k hk i => (hProps k hk i).2.2.2.1) t ht Z x hMacro hxMacro
  obtain ⟨_,_,_,_,_,_,_,_,_,hFD,_,_,_⟩ := hSpatial
  refine ⟨hFD.differentiableAt.hasFDerivAt,?_⟩
  simpa only [tailWeight,impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using hD

private theorem forcing_mono {Cgeometry K x y : ℝ} (hK : 16 ≤ K) (hx : 0 ≤ x) (hxy : x ≤ y) :
    forcing Cgeometry K x ≤ forcing Cgeometry K y := by
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Cgeometry) hK
  have hI : 0 ≤ impulseConstant := by dsimp only [impulseConstant]; positivity
  have hsq : x^2 ≤ y^2 := sq_le_sq₀ hx (hx.trans hxy) |>.mpr hxy
  unfold forcing
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hxy hsq) (mul_nonneg (by norm_num) (add_nonneg hCI hI)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxy) (mul_nonneg (by norm_num) hCB))) le_rfl

/-- One phase constant is fixed before all scales, cutoffs and actual
histories. The already activated donor coverage is an explicit material
input; the actual phase contribution and its L1/integral price are proved. -/
theorem exists_constant : ∃ C : ℝ, 0 < C ∧
    ∀ {q L B δ Cgeometry K te S a b : ℝ} {N n : ℕ} {hq₀ : 1 < q},
    3 ≤ q → Real.log 8 ≤ L → 0 ≤ δ → δ ≤ 1/64 → 16 ≤ K →
    1 ≤ n → n ≤ N → 0 ≤ a → b ≤ 1 → a ≤ te → 0 ≤ S → te+tau q L n*S ≤ b →
    ∀ (p : Parameters q L B N) (v0 : VortexState)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)),
    QuietHierarchyEulerParameterFamily.TagData eQ → QuietHierarchyInitialCarrier.PrefixData eQ δ →
    ∀ {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v0 ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p v0 eT → ∀ ψ : ℝ,
    NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p) →
    ActivatedCoverage q L δ Cgeometry K a b N (n-1) (eT ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 eT ψ) →
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v0 eT ψ
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    ∀ (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ), ClosedParameterData q L b n μ Φ →
    ∀ (j : Fin n), 2*d q L j ≤ δ*R L j →
    (∀ s ∈ Icc (0:ℝ) S, ∀ h : Fin 2,
      (actualParameters q L (μ h) j (Φ j.castSucc h) (time te (tau q L n) s)).1 ∈ smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) (time te (tau q L n) s)).2.2‖ ≤ 1/16) →
    (∀ s ∈ Icc (0:ℝ) S, ∀ h : Fin 2, ∀ k ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (Ω h) (time te (tau q L n) s)+(R L k:Plane))
        (δ*R L k) → μ h k i (time te (tau q L n) s) y=0) →
    let F := fun s => phaseRate q L N n j μ (Φ j.castSucc) (time te (tau q L n) s)
    ContinuousOn F (Icc (0:ℝ) S) ∧ IntegrableOn F (Icc 0 S) ∧
    (∀ s ∈ Icc (0:ℝ) S,
      F s=nativeRate q L N n j μ (Φ j.castSucc) (time te (tau q L n) s) ∧
      |F s| ≤ C*epsilon q L n*forcing Cgeometry K (te/tau q L n+s)) ∧
    ∀ U ∈ Icc (0:ℝ) S, IntervalIntegrable F volume 0 U ∧
      |∫ s in 0..U, F s| ≤ C*epsilon q L n*U*forcing Cgeometry K (te/tau q L n+U) := by
  obtain ⟨C,hC,hStatic⟩ := SourcePhaseProjection.exists_bound
  refine ⟨C,hC,?_⟩
  intro q L B δ Cgeometry K te S a b N n hq₀ hq hL hδ hδmax hK hn hnN ha hb hte hS hEnd
    p v0 eQ heQ hPrefixQ eT heT ψ hNeutral hCover
  dsimp only
  intro Φ hClosed j hSize hBox hMacro
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p v0 eT ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let f := fun s : ℝ => time te (tau q L n) s
  let F := fun s => phaseRate q L N n j μ (Φ j.castSucc) (f s)
  have hte0 : 0 ≤ te := ha.trans hte
  have hEnd1 : te+tau q L n*S ≤ 1 := hEnd.trans hb
  have hτ := tau_pos q L n
  have hf : Continuous f := by dsimp only [f,time]; fun_prop
  have ht (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc a b :=
    ⟨hte.trans (le_add_of_nonneg_right (mul_nonneg hτ.le hs.1)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have ht1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : f s ∈ Icc (0:ℝ) 1 := ⟨ha.trans (ht s hs).1,(ht s hs).2.trans hb⟩
  have hjN : (j:ℕ) ≤ N := j.isLt.le.trans hnN
  obtain ⟨hFQ,hΩQ,hΩQ1,hΩQTop,_,hTrQ,hTagsQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties heQ hPrefixQ p
  obtain ⟨hFT,hΩT,hΩT1,hΩTTop,_,hTrT,hTagsT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v0 heT ψ
  have hPC (h : Fin 2) : ContinuousOn
      (fun s => actualParameters q L (μ h) j (Φ j.castSucc h) (f s)) (Icc (0:ℝ) S) :=
    ((hClosed j.castSucc).1 h).2.comp hf.continuousOn (fun s hs => ⟨(ht1 s hs).1,(ht s hs).2⟩)
  have hCQ := history_continuous (q:=q) (L:=L) (N:=N) (n:=n) (j:=j) hjN hte0 hEnd1
    hFQ hΩQ hΩQ1 hΩQTop μQ (QuietHierarchyInitialCarrier.initialTag q L B p) hTrQ hTagsQ
    (fun s => actualParameters q L μQ j (Φ j.castSucc 0) (f s))
    (by simpa only [μ,Fin.isValue,ite_true] using hPC 0)
    (fun s hs => (hBox s hs 0).1)
  have hCT := history_continuous (q:=q) (L:=L) (N:=N) (n:=n) (j:=j) hjN hte0 hEnd1
    hFT hΩT hΩT1 hΩTTop μT (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v0 ψ) hTrT hTagsT
    (fun s => actualParameters q L μT j (Φ j.castSucc 1) (f s))
    (by simpa only [μ,Fin.isValue,show (1:Fin 2) ≠ 0 by decide,ite_false] using hPC 1)
    (fun s hs => (hBox s hs 1).1)
  have hFC : ContinuousOn F (Icc (0:ℝ) S) := by
    apply (hCT.sub hCQ).congr
    intro s _
    simp only [F,phaseRate,μ,f,Pi.sub_apply,Fin.isValue,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  have hAt (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : F s=nativeRate q L N n j μ (Φ j.castSucc) (f s) ∧
      |F s| ≤ C*epsilon q L n*forcing Cgeometry K (te/tau q L n+s) := by
    have hPQ := phase_from_weight (C:=C) hStatic hL hδ hδmax j.isLt.le hjN hFQ μQ
      (QuietHierarchyInitialCarrier.initialTag q L B p) hTrQ hTagsQ (ht1 s hs)
      (TransportedCanonicalReference.reference 1 (eQ p).vorticity (f s)) (hMacro s hs 0) hSize
      (actualParameters q L μQ j (Φ j.castSucc 0) (f s)) (hBox s hs 0).1 (hBox s hs 0).2
    have hPT := phase_from_weight (C:=C) hStatic hL hδ hδmax j.isLt.le hjN hFT μT
      (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v0 ψ) hTrT hTagsT (ht1 s hs)
      (TransportedCanonicalReference.reference 1 (eT ψ).vorticity (f s)) (hMacro s hs 1) hSize
      (actualParameters q L μT j (Φ j.castSucc 1) (f s)) (hBox s hs 1).1 (hBox s hs 1).2
    have hQ := quiet_weight hq hL hNeutral (ht1 s hs) (n:=n)
    let Z := TransportedCanonicalReference.reference 1 (eT ψ).vorticity (f s)
    obtain ⟨_,_,_,_,_,_,_,hT,_,_,_⟩ := at_time hq hL hδ hδmax hK hn (k:=n) le_rfl ha hb p v0 heT ψ
      hCover (ht s hs) (Z+(R L n:Plane)) (hMacro s hs 1)
      (Metric.mem_closedBall_self (mul_nonneg (mul_nonneg (by norm_num) hδ) (R_pos L n).le))
    have hAge : f s/tau q L n=te/tau q L n+s := by
      dsimp only [f,time]
      field_simp
    rw [hAge] at hQ hT
    constructor
    · dsimp only [F,phaseRate,nativeRate,μ]
      simp only [Fin.isValue,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
      rw [hPT.1,hPQ.1]
      ring
    · change |SourcePhaseProjection.projected _ (centeredUpper q L N n j μT (f s))-
        SourcePhaseProjection.projected _ (centeredUpper q L N n j μQ (f s))| ≤ _
      have hAbs := (abs_sub _ _).trans (add_le_add hPT.2 hPQ.2)
      apply hAbs.trans
      have hPay := add_le_add (mul_le_mul_of_nonneg_left hT hC.le) (mul_le_mul_of_nonneg_left hQ hC.le)
      exact hPay.trans_eq (by unfold forcing; ring)
  refine ⟨hFC,hFC.integrableOn_compact isCompact_Icc,hAt,?_⟩
  intro U hU
  have hFI : IntervalIntegrable F volume 0 U :=
    ((hFC.mono (Icc_subset_Icc le_rfl hU.2)).intervalIntegrable_of_Icc hU.1)
  refine ⟨hFI,?_⟩
  have hB (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : |F s| ≤ C*epsilon q L n*forcing Cgeometry K (te/tau q L n+U) :=
    (hAt s ⟨hs.1,hs.2.trans hU.2⟩).2.trans
      (mul_le_mul_of_nonneg_left (forcing_mono hK (add_nonneg (div_nonneg hte0 hτ.le) hs.1)
        (add_le_add le_rfl hs.2)) (mul_nonneg hC.le (epsilon_pos (L_pos_of_log_eight_le hL) q n).le))
  have hCompare := intervalIntegral.integral_mono_on hU.1 hFI.norm intervalIntegrable_const (fun s hs => by
    simpa only [Real.norm_eq_abs] using hB s hs)
  have hNorm := (intervalIntegral.norm_integral_le_integral_norm hU.1).trans hCompare
  rw [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hNorm
  exact hNorm.trans_eq (by ring)

end EulerLean.Patch.ActualCoarseUpperPhaseIntegral
