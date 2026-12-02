import EulerLean.Patch.HierarchySourceShapeRateC1
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Vortex.SourceProjectedExteriorDifference

/-!
# Exact actual hierarchy unstable residual at a selected time

Source PDF p.53 and source(4.7). SAME original canonical-total/tag flow,
INITIAL signed partition and probability data produce genuine weighted
integrability, actual normalized centroid jets and averaging errors.
The true fixed-chart chain rule then identifies the ACTUAL angle-free U
residual as the sum of the literal finite point offset, actual projected
remote field and actual projected patch error, with separate error bounds.

The arithmetic mean is frozen ONLY at the query to write the spatial test
H(x)=Vn(s,mean+x). Actual configuration reconstruction keeps the original
physical points; no moving-frame velocity, clock reset or physical phase
change is made. The exterior removes the ENTIRE observed configuration,
retaining all four signed tags at every remote index.

Only honest current stopped geometry is supplied. Current weighted rows,
probabilities, field identities, spatial regularity and centroid jets are
derived before use. No Pe, desired error/jet, relative envelope, common
recentered-ball containment, phase path or two-history bound is assumed.
This selected-time identity does not prove source(5.22) or a crossing.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUnstableResidualC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField FullChartSmooth
open scoped ENNReal Topology

/-- Literal finite point offset in the unstable coordinate. -/
def offset (θ₀ : ℝ) (p : Parameters) : ℝ :=
  ((fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p))
      (CenteredChart.axesCLM (field (inverseConfiguration p)))-
    OffsetErrors.centralShapeVelocity (inverseTuple p)).1.2.1

/-- Literal projection of the actual centroid averaging errors. -/
def patch (θ₀ : ℝ) (p : Parameters) (e : Configuration) : ℝ :=
  ((fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)) (CenteredChart.axesCLM e)).1.2.1

/-- Original transport gives the exact U residual and its two local error bounds. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∀ θ₀ : ℝ, ∀ p : FullChartSmooth.Parameters,
      p.1 ∈ smallSaddleBox → |p.2.1-θ₀| ≤ Real.pi/8 → ‖p.2.2‖ ≤ 1/16 →
      CenteredChart.axesCLM (y s)=FullChartSmooth.inverseTuple p →
      -- This center is a frozen spatial translation at the selected time only.
      let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
      let H:=fun x=>Vn s (m+x)
      let e:=fun j=>deriv (centroid (ν j)) s-
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
      let Ua:=fun z=>ActualSaddle.U (CenteredChart.axesCLM (y z)).1.1
        (CenteredChart.axesCLM (y z)).1.2
      let E:=(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,CorrectedEnergyStatic.variance (ν j s))
      (∀ j,Integrable (fun x:Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
      (∀ j,Integrable (fun x:Plane=>ν j s x • un s x) volume) ∧
      HasDerivAt y (fun j=>centroidRate (ν j) un s) s ∧
      HasDerivAt Ua (coordinateRate p.1*p.1.2.1+offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p H+patch θ₀ p e) s ∧
      deriv Ua s-coordinateRate p.1*p.1.2.1=offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p H+patch θ₀ p e ∧
      |offset θ₀ p|≤C*‖p.2.2‖^2 ∧ |patch θ₀ p e|≤C*E := by
  obtain ⟨Co,hCo,hOffset⟩:=OffsetErrors.source_box_shape_velocity_error
  obtain ⟨Cf,hCf,hForward⟩:=ForwardChart.source_box_forward_derivative_bound
  let C:=max Co (Cf*‖CenteredChart.axesCLM‖)+1
  have hCoC : Co≤C:=(le_max_left _ _).trans (by dsimp only [C];linarith)
  have hCfC : Cf*‖CenteredChart.axesCLM‖≤C:=
    (le_max_right _ _).trans (by dsimp only [C];linarith)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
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
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hε (j : Fin 4) : |strength j|=1 := by fin_cases j <;> norm_num [strength]
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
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
  have hD (j : Fin 4) : HasDerivAt (centroid (ν j)) (centroidRate (ν j) un s) s :=
    (hError.2.2 j).2.1
  have hy : HasDerivAt y (fun j=>centroidRate (ν j) un s) s:=hasDerivAt_pi.mpr hD
  have hJet : HasDerivAt y ((field (y s)+(fun j=>Vn s (y s j)))+e) s:=by
    apply hasDerivAt_pi.mpr
    intro j
    apply (hD j).congr_deriv
    rw [←(hD j).deriv]
    change deriv (centroid (ν j)) s=(field (y s) j+Vn s (y s j))+e j
    have he : PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j=
        field (y s) j+Vn s (y s j):=by
      simp only [PrescribedExteriorTransport.sourcePointVelocity,field_eq_sum_erase,y,ClusterCorrectedTransport.centers]
    change _=_+(deriv (centroid (ν j)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j)
    rw [←he]
    exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm
  let D:=fderiv ℝ (ForwardChart.forward θ₀) (inverseTuple p)
  let v:=D (CenteredChart.axesCLM ((field (y s)+(fun j=>Vn s (y s j)))+e))
  have hDomain : CenteredChart.axesCLM (y s)∈ForwardChart.domain θ₀:=by
    rw [hchart]
    exact LocalChart.physical_subset_forwardDomain θ₀
      (LocalChart.inverseTuple_mem_physicalDomain θ₀ p
        (LocalChart.source_box_mem_parameterDomain θ₀ p hp hθ))
  have hFull : HasDerivAt (fun z=>ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s:=by
    have hh:=((ForwardChart.contDiffAt_forward θ₀ _ hDomain).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt s (CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt s hJet)
    rw [hchart] at hh
    simpa only [D,v,Function.comp_def] using! hh
  let PU : Parameters →L[ℝ] ℝ:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ×ℝ×ℝ) (ℝ×Plane)))
  let Ua:=fun z=>ActualSaddle.U (CenteredChart.axesCLM (y z)).1.1
    (CenteredChart.axesCLM (y z)).1.2
  have hU : HasDerivAt Ua v.1.2.1 s:=by
    simpa only [Ua,PU,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',Function.comp_def,ForwardChart.forward] using!
      PU.hasFDerivAt.comp_hasDerivAt s hFull
  let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
  let H:=fun x=>Vn s (m+x)
  have hrec : (fun i=>m+inverseConfiguration p i)=y s:=by
    have hh:=OffsetErrors.configuration_reconstruction (y s)
    rw [hchart] at hh
    exact hh
  have hEval : (fun j=>Vn s (y s j))=fun j=>H (inverseConfiguration p j):=by
    funext j
    exact congrArg (Vn s) (congrFun hrec j).symm
  have hField : field (y s)=field (inverseConfiguration p):=by
    rw [OffsetErrors.field_eq_internal_field,hchart]
    rfl
  have hcoords:=SourceShapePathRegularity.coordinates_eq p hp (rfl:inverseTuple p=inverseTuple p)
  have hCentral : (OffsetErrors.centralShapeVelocity (inverseTuple p)).1.2.1=
      coordinateRate p.1*p.1.2.1:=by
    simp only [OffsetErrors.centralShapeVelocity,hcoords.1,hcoords.2.1,hcoords.2.2]
  have hv : v.1.2.1=coordinateRate p.1*p.1.2.1+offset θ₀ p+
      SourceProjectedExteriorDifference.projected θ₀ p H+patch θ₀ p e:=by
    dsimp only [v]
    rw [map_add,map_add,map_add,map_add,hField,hEval]
    change (D (CenteredChart.axesCLM (field (inverseConfiguration p)))+
      D (CenteredChart.axesCLM (fun j=>H (inverseConfiguration p j)))+
      D (CenteredChart.axesCLM e)).1.2.1=coordinateRate p.1*p.1.2.1+
      ((D (CenteredChart.axesCLM (field (inverseConfiguration p)))-
        OffsetErrors.centralShapeVelocity (inverseTuple p))).1.2.1+
      (D (CenteredChart.axesCLM (fun j=>H (inverseConfiguration p j)))).1.2.1+
      (D (CenteredChart.axesCLM e)).1.2.1
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,hCentral]
    ring
  have hOff : |offset θ₀ p|≤C*‖p.2.2‖^2:=by
    have hh:=hOffset θ₀ p hp hθ hξ
    let z:=D (CenteredChart.axesCLM (field (inverseConfiguration p)))-
      OffsetErrors.centralShapeVelocity (inverseTuple p)
    have hProj : |offset θ₀ p|≤‖z‖:=
      ((norm_fst_le z.1.2).trans (norm_snd_le z.1)).trans (norm_fst_le z)
    exact hProj.trans (hh.trans (mul_le_mul_of_nonneg_right hCoC (sq_nonneg _)))
  have hPatch : |patch θ₀ p e|≤C*E:=by
    have hFn : ‖D‖≤Cf:=by
      have hh:=hForward θ₀ p hp hθ hξ
      linarith only [hh,norm_nonneg (fderiv ℝ (fderiv ℝ (ForwardChart.forward θ₀)) (inverseTuple p))]
    have he : ‖e‖≤E:=(pi_norm_le_iff_of_nonneg ((norm_nonneg (e 0)).trans (hE 0))).mpr hE
    have hEn : 0≤E:=(norm_nonneg (e 0)).trans (hE 0)
    let z:=D (CenteredChart.axesCLM e)
    have hProj : |patch θ₀ p e|≤‖z‖:=
      ((norm_fst_le z.1.2).trans (norm_snd_le z.1)).trans (norm_fst_le z)
    apply hProj.trans
    calc
      ‖z‖≤‖D‖*‖CenteredChart.axesCLM e‖:=D.le_opNorm _
      _≤Cf*(‖CenteredChart.axesCLM‖*E):=mul_le_mul hFn
        ((CenteredChart.axesCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
        (norm_nonneg _) hCf.le
      _=(Cf*‖CenteredChart.axesCLM‖)*E:=by ring
      _≤C*E:=mul_le_mul_of_nonneg_right hCfC hEn
  refine ⟨hVarI,fun j=>(hError.2.2 j).1,hy,hU.congr_deriv hv,?_,hOff,hPatch⟩
  rw [hU.deriv,hv]
  ring

end EulerLean.Patch.HierarchySourceUnstableResidualC1
