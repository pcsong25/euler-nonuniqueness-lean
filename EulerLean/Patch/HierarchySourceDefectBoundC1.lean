import EulerLean.Patch.SourceNormalizedCentroidErrorC1
import EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.SourceActionRotationC0
import EulerLean.Patch.SourceDefectGradientSplit
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual normalized hierarchy source defect

Source PDF pp.23--24,33--34, (3.11),(4.8). SAME original canonical
flow/total and all-tag transport, INITIAL signed partition/probabilities,
and honest current stopped geometry derive every centroid jet and error.
The actual remote field is identified BEFORE spatial smoothness/estimates.
ONE convex region contains all normalized centroids; the actual source
chart derives radius two about their true mean and the rigid residual.

The literal sourceDefect uses the DERIVED derivative of the actual mean
and tau times the actual physical action rotation. No mean/centroid jet,
error, desired defect/field identity/norm, endpoint jet, phase choice,
concentration or numerical budget certificate is assumed. The universal
shape coefficient is chosen before ALL scales, data, times and cutoffs.
This is an instantaneous bound, not an integrated (4.8) budget/history.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceDefectBoundC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology NNReal

/-- A single proved source-chart coefficient, with no history or scale argument. -/
def shapeConstant : ℝ := Classical.choose SourceRigidResidual.actual_source_box_bound

theorem one_le_shapeConstant : 1≤shapeConstant :=
  (Classical.choose_spec SourceRigidResidual.actual_source_box_bound).1

/-- Genuine source defect at each interior query on the original affine clock. -/
theorem defect_bound {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin)
    (hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ A0 U0 V0 θ : ℝ, ∀ ξ : Plane,
      |A0-1|≤1/16 → |U0|≤1/16 → |V0|≤1/16 → ‖ξ‖≤1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple ((A0,U0,V0),(θ,ξ)) →
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      O s=-1/Intrinsic.A (CenteredChart.axesCLM (y s)).1.1 (CenteredChart.axesCLM (y s)).1.2 ∧
      (PrescribedExteriorTransport.sourceDefect strength ν Vn (SourceMeanCenter.center ν)
        (deriv (SourceMeanCenter.center ν)) O s : ℝ)≤
        shapeConstant*(|U0|+|V0|+‖ξ‖)+256*τ*Scales.h L^Scales.beta q+
          (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑ j,CorrectedEnergyStatic.variance (ν j s)) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vp := ClusterVarianceDynamics.exteriorField (fun j => Scales.Gamma q L n*strength j) (μ n)
    (fun t => canonicalVelocity (Ω t))
  let W := velocity tin τ d Vp
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hε (j : Fin 4) : |strength j|=1 := by fin_cases j <;> norm_num [strength]
  have hActionEq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) S) :
      A z=SourceActionRotationC0.action d (μ n) (time tin τ z) := by
    have hCent (j : Fin 4) : centers ν j z=d⁻¹ • centers (μ n) j (time tin τ z) :=
      ((SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop
        (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hc n hnN j) (hμ n hnN j)).2.2.1 z hz).2.2
    have hhalf (a b : Plane) : (d⁻¹ • a-d⁻¹ • b)/(2 : Plane)=(2*d)⁻¹ • (a-b) := by
      simp only [Complex.real_smul,div_eq_mul_inv]
      push_cast
      simp only [mul_inv_rev]
      ring
    change Intrinsic.A ((centers ν 0 z-centers ν 1 z)/(2 : Plane))
      ((centers ν 2 z-centers ν 3 z)/(2 : Plane))=_
    simp_rw [hCent]
    exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
  let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep A0 U0 V0 θ ξ hA hU hV hξ hchart
  have hsC := Ioo_subset_Icc_self hs
  have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hsC.1),
      by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le,hEnd]⟩
  let U := Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  have hCurrent (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Integrable (μ k j (time tin τ s)) volume :=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) _ ht).1
  have hVp : Vp (time tin τ s)=HierarchyExteriorFiniteGradient.field q L N n strength
      (fun k j => μ k j (time tin τ s)) := by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN strength hflow hΩtr μ μ₀
      htr hInit h1 hTop _ ht x).2.2
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (Vp (time tin τ s)) U := by
    rw [hVp]
    exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
      (fun k j => μ k j (time tin τ s)) Z hCurrent hcarrier).1
  have hTube (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (centers (μ n) j (time tin τ s)) (d*(2*r))) : x ∈ U := by
    have htri := dist_triangle x (centers (μ n) j (time tin τ s)) (Z+(Scales.R L n : Plane))
    have hxc := Metric.mem_closedBall.mp hx
    have hbc := Metric.mem_closedBall.mp (hCenters j)
    change dist x (Z+(Scales.R L n : Plane)) < 2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  have hError := SourceNormalizedCentroidErrorC1.bound_at (τ := τ) hT hd (Scales.Gamma_pos q L n) rfl hS htin hEnd
    hflow hΩtr hΩ1 hΩTop strength hε (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
    (hpos n hnN) (hmass n hnN) (hc n hnN) (hμ n hnN) s hs hr hell hrl hsupp hsep Metric.isOpen_ball hSlice hTube
  have hW : W s=Vn s := funext (fun x => (hError.1 x).symm)
  have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) W s=
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s := by
    change (eLpNorm (fderiv ℝ (fderiv ℝ (W s))) ⊤ _).toReal=
      (eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ _).toReal
    rw [hW]
  have hPoint (i : Fin 4) : PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) W s i=
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i := by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,hW]
  let I := fun j => CorrectedEnergyStatic.variance (ν j s)
  let H := SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s
  have hVarI (j : Fin 4) : Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume := by
    have hTopN : MemLp (ν j s) ⊤ volume := SpatialLpScaling.memLp_density hd 1
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ ht).1
    have hsC : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers ν j s) r → ν j s x=0 :=
      (hsupp j).mono (fun x hx hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin)))
    have hMoment : ContinuousOn (fun x : Plane => ‖x-centers ν j s‖^2)
        (Metric.closedBall (centers ν j s) r) := by fun_prop
    simpa only [smul_eq_mul] using CenteredDensityEstimate.integrable_weighted hTopN hsC hMoment
  have hI (j : Fin 4) : 0 ≤ I j := by
    have hp := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hNpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ ν j s x := by
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hp.2.1]
        with x hx
      exact mul_nonneg (by positivity : 0 ≤ d^2/1) hx
    exact integral_nonneg_of_ae (hNpos.mono (fun x hx => mul_nonneg hx (sq_nonneg _)))
  let E := (1024/ell^3+H)*(∑ j, I j)
  let e := fun j => deriv (centroid (ν j)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
  have hE (j : Fin 4) : ‖e j‖ ≤ E := by
    have hh := (hError.2.2 j).2.2
    rw [hHN,hPoint] at hh
    have hi : I j ≤ ∑ j, I j := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ j)
    have hH : 0 ≤ H := ENNReal.toReal_nonneg
    change ‖e j‖ ≤ (256*(4 : ℝ)/ell^3)*(∑ j, I j)+H*I j at hh
    norm_num only [show (256 : ℝ)*4=1024 by norm_num] at hh
    dsimp only [E]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hi hH]
  have hRot : O s=-1/A s := by
    dsimp only [O,SourceActionRotationC0.rotation]
    rw [←hActionEq s hsC]
    simp only [mul_inv,mul_neg,←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul,neg_div,one_div]
  have hMean : SourceMeanCenter.center ν s=SourceRigidResidual.mean (y s) := by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑ j,y s j=SourceRigidResidual.mean (y s)
    norm_num only [Fintype.card_fin]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
    change ((1/4:ℝ):Plane)*(y s 0+(y s 1+(y s 2+y s 3)))=
      (y s 0+y s 1+y s 2+y s 3)/4
    push_cast
    ring
  have hPoint0 (j : Fin 4) :
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) 0 s j=field (y s) j := by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,Pi.zero_apply,add_zero,field_eq_sum_erase]
    rfl
  have hPointMean : SourceDefectMeanError.pointMean strength ν 0 s=SourceRigidResidual.mean (field (y s)) := by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑ j,
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) 0 s j=_
    simp_rw [hPoint0]
    norm_num only [Fintype.card_fin]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
    change ((1/4:ℝ):Plane)*(field (y s) 0+(field (y s) 1+(field (y s) 2+field (y s) 3)))=
      (field (y s) 0+field (y s) 1+field (y s) 2+field (y s) 3)/4
    push_cast
    ring
  have hRadius (j : Fin 4) : ‖centers ν j s-SourceMeanCenter.center ν s‖≤2 := by
    have hg:=CenteredGeometry.source_box_geometry A0 U0 V0 θ ξ hA hU hV hξ
    have hstate : CenteredGeometry.points (CenteredChart.axesCLM (y s)).2
        (CenteredChart.axesCLM (y s)).1.1 (CenteredChart.axesCLM (y s)).1.2=
          FullChartSmooth.inverseConfiguration ((A0,U0,V0),(θ,ξ)) := by rw [hchart];rfl
    have hrec:=OffsetErrors.configuration_reconstruction (y s)
    change (fun k=>SourceRigidResidual.mean (y s)+CenteredGeometry.points (CenteredChart.axesCLM (y s)).2
      (CenteredChart.axesCLM (y s)).1.1 (CenteredChart.axesCLM (y s)).1.2 k)=y s at hrec
    rw [hstate] at hrec
    have hj:=congrFun hrec j
    rw [hMean]
    change ‖y s j-SourceRigidResidual.mean (y s)‖≤2
    rw [show y s j-SourceRigidResidual.mean (y s)=
      FullChartSmooth.inverseConfiguration ((A0,U0,V0),(θ,ξ)) j by rw [←hj];abel]
    exact hg.2.1 j
  have hShape0 : 0≤shapeConstant*(|U0|+|V0|+‖ξ‖) :=
    mul_nonneg (le_trans (by norm_num) one_le_shapeConstant) (by positivity)
  have hInternal : (PrescribedExteriorTransport.sourceDefect strength ν 0 (SourceMeanCenter.center ν)
      (SourceDefectMeanError.pointMean strength ν 0) O s : ℝ)≤
      shapeConstant*(|U0|+|V0|+‖ξ‖) := by
    have hComp (j : Fin 4) : ‖PrescribedExteriorTransport.sourceRelativeVelocity strength ν 0
        (SourceMeanCenter.center ν) (SourceDefectMeanError.pointMean strength ν 0) O s j‖≤
        shapeConstant*(|U0|+|V0|+‖ξ‖) := by
      have hr := (Classical.choose_spec SourceRigidResidual.actual_source_box_bound).2
        A0 U0 V0 θ ξ (y s) hA hU hV hξ hchart j
      change ‖SourceRigidResidual.residual (A s) (y s) j‖≤_ at hr
      simpa only [PrescribedExteriorTransport.sourceRelativeVelocity,hPoint0,hPointMean,hMean,hRot,
        SourceRigidResidual.residual,y,shapeConstant] using! hr
    have hSup : PrescribedExteriorTransport.sourceDefect strength ν 0 (SourceMeanCenter.center ν)
        (SourceDefectMeanError.pointMean strength ν 0) O s≤
        Real.toNNReal (shapeConstant*(|U0|+|V0|+‖ξ‖)) := by
      apply Finset.sup_le
      intro j _
      apply NNReal.coe_le_coe.mp
      rw [coe_nnnorm,Real.coe_toNNReal _ hShape0]
      exact hComp j
    have hh:=NNReal.coe_le_coe.mpr hSup
    simpa only [Real.coe_toNNReal _ hShape0] using hh
  have hJets (j : Fin 4) : HasDerivAt (centers ν j)
      (PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j+e j) s := by
    have hh:=(hError.2.2 j).2.1
    apply hh.congr_deriv
    rw [←hh.deriv]
    dsimp only [e,ClusterCorrectedTransport.centers]
    abel
  have hGrad:=HierarchyNormalizedSourceConvexGradient.gradient_bound hq hL hScale hδ hδmax hnN strength hε
    hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht Z hcarrier hCenters
  have hAll:=SourceDefectGradientSplit.actual_defect_le strength ν Vn O e hJets
    hGrad.2.2.1 hGrad.2.2.2.1 (fun x hx=>(hGrad.2.2.2.2.1 x hx).1)
    (fun x hx=>(hGrad.2.2.2.2.1 x hx).2) hRadius
  have hAvg : (Fintype.card (Fin 4):ℝ)⁻¹*∑ j,‖e j‖≤E := by
    have hh:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>hE j)
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh ⊢
    linarith
  refine ⟨hVarI,hRot,?_⟩
  have hh:=hAll.trans (add_le_add (add_le_add hInternal le_rfl) hAvg)
  convert hh using 1 <;> (first | rfl | dsimp only [E,H,I];ring)

end EulerLean.Patch.HierarchySourceDefectBoundC1
