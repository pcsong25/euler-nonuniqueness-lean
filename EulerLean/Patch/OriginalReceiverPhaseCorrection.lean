import EulerLean.Vortex.PhasePrimitive
import EulerLean.Vortex.SourcePhaseRateDifference
import EulerLean.Vortex.SourceSaddleRateDifference
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Patch.HierarchySourcePhaseRateC1
import EulerLean.Patch.CanonicalSourceCommonPhaseC1
import EulerLean.Patch.SourceCommonPhaseReconstruction
import EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceQuietChartPaths

/-! The smooth P(U) correction on the whole small source chart, including U=0.
Printed pp61–62 distinguish this angular correction from the scalar time delay. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverPhaseCorrection
open Set Filter MeasureTheory Vortex Vortex.Intrinsic Vortex.FullChartSmooth
open Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1 ConfigurationField
open scoped Topology Interval ENNReal

theorem branch_cancellation {u : ℝ} (hu : |u| ≤ 1/16) :
    coordinatePhaseRate (1,u,0)+1 =
      PhasePrimitive.integrand u * (coordinateRate (1,u,0)*u) := by
  let p : Parameters := ((1,u,0),(0,0))
  let z := (inverseTuple p).1.1
  let w := (inverseTuple p).1.2
  have hp : p.1 ∈ smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hq : inverseTuple p ∈ LocalChart.physicalDomain 0 :=
    LocalChart.inverseTuple_mem_physicalDomain 0 p
      (LocalChart.source_box_mem_parameterDomain 0 p hp (by simp only [p,sub_self,abs_zero]; positivity))
  obtain ⟨hz,hw⟩ := LocalChart.physical_nonzero 0 _ hq
  obtain ⟨hA,hU,hV⟩ := SourceShapePathRegularity.coordinates_eq p hp (q:=inverseTuple p) rfl
  change A z w = 1 at hA
  change ActualSaddle.U z w = u at hU
  change ActualSaddle.V z w = 0 at hV
  have hR : 1/2 < R z w := by
    have hh := PhasePrimitive.radius_gt_half (u:=u) (by linarith [(abs_le.mp hu).1])
    have he := PhasePrimitive.radius_actualU hz hw hA hV
    rw [hU] at he
    rw [he] at hh
    exact hh
  have hc := PhasePrimitive.radialIntegrand_mul_branchRate_branchU hR
  have hId : PhasePrimitive.integrand u*(ActualSaddle.rate z w*u)=PhasePrimitive.phaseDrift (R z w) := by
    rw [←hU,PhasePrimitive.integrand,PhasePrimitive.radius_actualU hz hw hA hV,
      PhasePrimitive.actual_rate_eq_branchRate hz hw hA hV hq.2.1,
      Outgoing.U_eq hz hw hA hV]
    exact hc
  have hRate := actual_rate_eq_coordinateRate 0 _ hq
  have hPhase := actual_phase_eq_coordinatePhaseRate 0 _ hq
  rw [hA,hU,hV] at hRate hPhase
  have hm := PhasePrimitive.mean_velocity_add_one hz hw hA hV
  rw [hA] at hm
  rw [←hPhase,hm]
  rw [←hRate]
  exact hId.symm

private theorem two_columns {a b C x y : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |a*x+b*y| ≤ C*(|x|+|y|) := by
  calc
    _ ≤ |a*x|+|b*y| := abs_add_le _ _
    _ = |a| * |x|+|b| * |y| := by rw [abs_mul,abs_mul]
    _ ≤ C* |x|+C* |y| := add_le_add
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    _ = _ := by ring

theorem exists_internal_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ p ∈ smallSaddleBox,
      |coordinatePhaseRate p+1-PhasePrimitive.integrand p.2.1*(coordinateRate p*p.2.1)| ≤
        C*(|p.1-1|+|p.2.2|) := by
  obtain ⟨Cp,hCp,hPhase⟩ := SourcePhaseRateDifference.exists_bound
  obtain ⟨Ca,hCa,hRate⟩ := SourceSaddleRateDifference.exists_bound
  obtain ⟨Ci,hCi,hInt⟩ := PhasePrimitive.exists_bound_deriv_P_near_zero
  refine ⟨Cp+Ci*Ca,by nlinarith,?_⟩
  intro p hp
  let p0 : ℝ×ℝ×ℝ := (1,p.2.1,0)
  have hU : |p.2.1| ≤ 1/16 := abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩
  have hp0 : p0 ∈ smallSaddleBox := by
    refine ⟨?_,hp.2.1,?_⟩ <;> norm_num [p0]
  have hPB := (hPhase p hp p0 hp0).2
  have hAB := (hRate p hp p0 hp0).2.1
  have hPg : |coordinatePhaseRate p-coordinatePhaseRate p0| ≤ Cp*(|p.1-1|+|p.2.2|) := by
    rw [SourcePhaseRateDifference.column_difference hp hp0]
    simp only [p0,sub_self,mul_zero,add_zero,sub_zero]
    exact two_columns (by linarith only [hPB,abs_nonneg (SourcePhaseRateDifference.coefficientU p p0), abs_nonneg (SourcePhaseRateDifference.coefficientV p p0)])
      (by linarith only [hPB,abs_nonneg (SourcePhaseRateDifference.coefficientA p p0), abs_nonneg (SourcePhaseRateDifference.coefficientU p p0)])
  have hAg : |coordinateRate p-coordinateRate p0| ≤ Ca*(|p.1-1|+|p.2.2|) := by
    rw [SourceSaddleRateDifference.column_difference hp hp0]
    simp only [p0,sub_self,mul_zero,add_zero,sub_zero]
    exact two_columns (by linarith only [hAB,abs_nonneg (SourceSaddleRateDifference.coefficientU p p0), abs_nonneg (SourceSaddleRateDifference.coefficientV p p0)])
      (by linarith only [hAB,abs_nonneg (SourceSaddleRateDifference.coefficientA p p0), abs_nonneg (SourceSaddleRateDifference.coefficientU p p0)])
  have hi : |PhasePrimitive.integrand p.2.1| ≤ Ci := by
    have hh := hInt p.2.1 ⟨by linarith [(abs_le.mp hU).1],by linarith [(abs_le.mp hU).2]⟩
    rwa [(PhasePrimitive.hasDerivAt_P (u:=p.2.1) (by linarith [(abs_le.mp hU).1])).deriv] at hh
  have he : coordinatePhaseRate p+1-PhasePrimitive.integrand p.2.1*(coordinateRate p*p.2.1)=
      (coordinatePhaseRate p-coordinatePhaseRate p0)-
        PhasePrimitive.integrand p.2.1*((coordinateRate p-coordinateRate p0)*p.2.1) := by
    have hc := branch_cancellation hU
    change coordinatePhaseRate p0+1=PhasePrimitive.integrand p.2.1*(coordinateRate p0*p.2.1) at hc
    nlinarith only [hc]
  rw [he]
  have hProd : |PhasePrimitive.integrand p.2.1*((coordinateRate p-coordinateRate p0)*p.2.1)| ≤
      Ci*(Ca*(|p.1-1|+|p.2.2|)) := by
    rw [abs_mul,abs_mul]
    have hU1 : |p.2.1| ≤ 1 := hU.trans (by norm_num)
    have ha := mul_le_mul hAg hU1 (abs_nonneg _) (by positivity : 0≤Ca*(|p.1-1|+|p.2.2|))
    simpa only [mul_one] using mul_le_mul hi ha (by positivity) hCi.le
  have ht := abs_add_le (coordinatePhaseRate p-coordinatePhaseRate p0)
    (-(PhasePrimitive.integrand p.2.1*((coordinateRate p-coordinateRate p0)*p.2.1)))
  rw [abs_neg,←sub_eq_add_neg] at ht
  exact (ht.trans (add_le_add hPg hProd)).trans_eq (by ring)

private theorem exists_chart_jet_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (θ0 : ℝ) (p : Parameters) (v : Parameters) (E : ℝ), p.1 ∈ smallSaddleBox →
    |p.2.1-θ0| ≤ Real.pi/8 →
    ∀ (γ : ℝ → AxesOffset) (t : ℝ), γ t=inverseTuple p →
    HasDerivAt (fun s => ForwardChart.forward θ0 (γ s)) v t →
    ‖v-OffsetErrors.centralShapeVelocity (γ t)‖ ≤ E →
    let slope := v.2.1+1-PhasePrimitive.integrand p.1.2.1*v.1.2.1
    HasDerivAt (fun s => ForwardChart.meanAngle θ0 (γ s).1.1 (γ s).1.2+s-
      PhasePrimitive.P (ActualSaddle.U (γ s).1.1 (γ s).1.2)) slope t ∧
    |slope| ≤ C*(|p.1.1-1|+|p.1.2.2|+E) := by
  obtain ⟨C0,hC0,hInternal⟩ := exists_internal_bound
  obtain ⟨Ci,hCi,hInt⟩ := PhasePrimitive.exists_bound_deriv_P_near_zero
  refine ⟨C0+1+Ci,by linarith,?_⟩
  intro θ0 p v E hp hθ γ t hchart hJet hError
  dsimp only
  have hU : |p.1.2.1| ≤ 1/16 := abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2⟩
  have hCoords := SourceShapePathRegularity.coordinates_eq p hp hchart
  have hUJ : HasDerivAt (fun s => ActualSaddle.U (γ s).1.1 (γ s).1.2) v.1.2.1 t :=
    hJet.fst.snd.fst
  have hφJ : HasDerivAt (fun s => ForwardChart.meanAngle θ0 (γ s).1.1 (γ s).1.2) v.2.1 t :=
    hJet.snd.fst
  have hPJ := (PhasePrimitive.hasDerivAt_P (u:=ActualSaddle.U (γ t).1.1 (γ t).1.2)
    (by rw [hCoords.2.1]; linarith [(abs_le.mp hU).1])).comp t hUJ
  rw [hCoords.2.1] at hPJ
  refine ⟨by simpa only [id_eq,Function.comp_def,Pi.add_apply,Pi.sub_apply] using! (hφJ.add (hasDerivAt_id t)).sub hPJ,?_⟩
  have hPhys : γ t ∈ LocalChart.physicalDomain θ0 := by
    rw [hchart]
    exact LocalChart.inverseTuple_mem_physicalDomain θ0 p
      (LocalChart.source_box_mem_parameterDomain θ0 p hp hθ)
  have hCentralU : (OffsetErrors.centralShapeVelocity (γ t)).1.2.1=
      coordinateRate p.1*p.1.2.1 := by
    change coordinateRate (_,_,_)*ActualSaddle.U _ _=_
    rw [hCoords.1,hCoords.2.1,hCoords.2.2]
  have hCentralPhase : (OffsetErrors.centralShapeVelocity (γ t)).2.1=coordinatePhaseRate p.1 := by
    change -A _ _/R _ _^2-2*A _ _*B _ _^2/(R _ _^2*Delta _ _)=_
    rw [actual_phase_eq_coordinatePhaseRate θ0 _ hPhys,hCoords.1,hCoords.2.1,hCoords.2.2]
  have hUE : |v.1.2.1-coordinateRate p.1*p.1.2.1| ≤ E := by
    have hh := (norm_fst_le (v-OffsetErrors.centralShapeVelocity (γ t)).1.2).trans
      ((norm_snd_le (v-OffsetErrors.centralShapeVelocity (γ t)).1).trans
        (norm_fst_le (v-OffsetErrors.centralShapeVelocity (γ t))))
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,hCentralU] using hh.trans hError
  have hφE : |v.2.1-coordinatePhaseRate p.1| ≤ E := by
    have hh := (norm_fst_le (v-OffsetErrors.centralShapeVelocity (γ t)).2).trans
      (norm_snd_le (v-OffsetErrors.centralShapeVelocity (γ t)))
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,hCentralPhase] using hh.trans hError
  have hi : |PhasePrimitive.integrand p.1.2.1| ≤ Ci := by
    have hh := hInt p.1.2.1 ⟨by linarith [(abs_le.mp hU).1],by linarith [(abs_le.mp hU).2]⟩
    rwa [(PhasePrimitive.hasDerivAt_P (u:=p.1.2.1) (by linarith [(abs_le.mp hU).1])).deriv] at hh
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hError
  have he : v.2.1+1-PhasePrimitive.integrand p.1.2.1*v.1.2.1=
    (coordinatePhaseRate p.1+1-PhasePrimitive.integrand p.1.2.1*(coordinateRate p.1*p.1.2.1))+
      (v.2.1-coordinatePhaseRate p.1)-
      PhasePrimitive.integrand p.1.2.1*(v.1.2.1-coordinateRate p.1*p.1.2.1) := by ring
  rw [he]
  have hb := abs_add_le
    ((coordinatePhaseRate p.1+1-PhasePrimitive.integrand p.1.2.1*(coordinateRate p.1*p.1.2.1))+
      (v.2.1-coordinatePhaseRate p.1))
    (-(PhasePrimitive.integrand p.1.2.1*(v.1.2.1-coordinateRate p.1*p.1.2.1)))
  rw [abs_neg,←sub_eq_add_neg,abs_mul] at hb
  have hpE := mul_le_mul hi hUE (abs_nonneg _) hCi.le
  have hsum := hb.trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hInternal p.1 hp) hφE)) hpE)
  exact hsum.trans (by nlinarith [abs_nonneg (p.1.1-1),abs_nonneg p.1.2.2])

theorem exists_hierarchy_jet : ∃ C : ℝ, 0 < C ∧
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
      (∀ j, Integrable (fun x : Plane => ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt y (fun j => centroidRate (ν j) un s) s ∧
      ∃ v : FullChartSmooth.Parameters,
        HasDerivAt (fun z => ForwardChart.forward θ₀ (CenteredChart.axesCLM (y z))) v s ∧
        let slope := v.2.1+1-PhasePrimitive.integrand p.1.2.1*v.1.2.1
        HasDerivAt (fun z => ForwardChart.meanAngle θ₀
          (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2+z-
          PhasePrimitive.P (ActualSaddle.U
            (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2)) slope s ∧
        |slope| ≤ C*(|p.1.1-1|+|p.1.2.2|+‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
          (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑ j, CorrectedEnergyStatic.variance (ν j s))) := by
  obtain ⟨C0,hC0,hCorrection⟩ := exists_chart_jet_bound
  obtain ⟨C1,hC1,hPhase⟩ := HierarchySourcePhaseRateC1.exists_bound
  refine ⟨C0*(1+C1),by positivity,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  obtain ⟨hVarI,hy,v,hv,hBound,_,_⟩ := hPhase hT hq hL hScale hδ hδmax hnN hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  let E := ‖p.2.2‖^2+τ*Scales.h L^Scales.beta q+
    (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
      (∑ j, CorrectedEnergyStatic.variance (ν j s))
  change ‖v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))‖≤C1*E at hBound
  have hE0 : 0 ≤ E := by
    nlinarith only [norm_nonneg (v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))),hBound,hC1]
  obtain ⟨hJet,hErr⟩ := hCorrection θ₀ p v (C1*E) hp hθ
    (fun z=>CenteredChart.axesCLM (y z)) s hchart hv hBound
  refine ⟨hVarI,hy,v,hv,hJet,?_⟩
  have hz := mul_nonneg hC1.le (add_nonneg (abs_nonneg (p.1.1-1)) (abs_nonneg p.1.2.2))
  have hh : |p.1.1-1|+|p.1.2.2|+C1*E ≤ (1+C1)*(|p.1.1-1|+|p.1.2.2|+E) := by
    nlinarith only [hz,hE0]
  exact (hErr.trans (mul_le_mul_of_nonneg_left hh hC0.le)).trans_eq (by dsimp only [E];ring)

theorem exists_canonical_history : ∃ Cphase : ℝ, 0 < Cphase ∧
    ∀ {T q L δ Cvar r : ℝ} (_hT : 0 < T) (_hT1 : T ≤ 1)
    (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L) (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64) (_hCvar : 0 ≤ Cvar) (_hr : 0 < r) (_hrmax : r ≤ 1/16)
    {n N : ℕ} (_hnN : n ≤ N) (_hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (_hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (_hVariance : ∀ t ∈ Icc (0:ℝ) T,(∑ j,CorrectedEnergyStatic.variance (μ n j t))≤4*Cvar*(Scales.a q L n)^2),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let y := fun s j => centers ν j s
    let γ := fun s => CenteredChart.axesCLM (y s)
    let A := fun s => Intrinsic.A (γ s).1.1 (γ s).1.2
    let U := fun s => ActualSaddle.U (γ s).1.1 (γ s).1.2
    let V := fun s => ActualSaddle.V (γ s).1.1 (γ s).1.2
    let ξ := fun s => (γ s).2
    (∀s∈Icc (0:ℝ) S,∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (y s j) r→ν j s x=0) →
    (∀s∈Icc (0:ℝ) S,γ s∈SourceQuietChartClosure.sourceBox) →
    ∃ θ : ℝ→ℝ,AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧
      θ 0=Complex.arg (γ 0).1.1-SourceCommonPhasePaths.relativePhase (γ 0).1/2 ∧
      (∀s∈Icc (0:ℝ) S,γ s=inverseTuple ((A s,U s,V s),(θ s,ξ s))) ∧
      let R := fun s=>θ s+s-PhasePrimitive.P (U s)
      let cost := fun s=>|A s-1|+|V s|+‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
        (4*Cvar*(8192+256))*(Scales.eta q L n)^2
      AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
      IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧
      IntervalIntegrable cost volume 0 S ∧
      (∀s∈Ioo (0:ℝ) S,|deriv R s|≤Cphase*cost s) ∧
      ∀s∈Icc (0:ℝ) S,
        (∫v in 0..s,|deriv R v|)≤Cphase*(∫v in 0..s,cost v) ∧
        |R s-R 0|≤Cphase*(∫v in 0..s,cost v) := by
  obtain ⟨Cphase,hCphase,hPoint⟩ := exists_hierarchy_jet
  refine ⟨Cphase,hCphase,?_⟩
  intro T q L δ Cvar r hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax n N hnN hMargin
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hVariance
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let y := fun s j=>centers ν j s
  let γ := fun s=>CenteredChart.axesCLM (y s)
  let A := fun s=>Intrinsic.A (γ s).1.1 (γ s).1.2
  let U := fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
  let V := fun s=>ActualSaddle.V (γ s).1.1 (γ s).1.2
  let ξ := fun s=>(γ s).2
  have hd : 0<d := Scales.d_pos q L n
  have hτ : 0<τ := Scales.tau_pos q L n
  have hS : 0<S := div_pos hT hτ
  have hEnd : (0:ℝ)+τ*S=T := by dsimp only [S];field_simp;ring
  have hTime (s:ℝ)(hs:s∈Icc (0:ℝ) S):time 0 τ s∈Icc (0:ℝ) T := by
    change 0+τ*s∈Icc (0:ℝ) T
    refine ⟨by simpa only [zero_add] using mul_nonneg hτ.le hs.1,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]
  intro hSupp hBox
  obtain ⟨hMom,hγAC,hγD,θ,hθAC,hθC,hθ0,hθD,hPolar,hθJet⟩ :=
    CanonicalSourceCommonPhaseC1.source_data hT hd hτ hS (by norm_num : (0:ℝ)≤0) hEnd.le
      hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
      (hc n hnN) (hμ n hnN) hBox
  have hChart (s:ℝ)(hs:s∈Icc (0:ℝ) S) : γ s=inverseTuple ((A s,U s,V s),(θ s,ξ s)) := by
    obtain ⟨a,ha⟩ := SourceQuietChartClosure.physical_anchor (hBox s hs)
    exact (SourceCommonPhaseReconstruction.inverseTuple_of_polars (θ s) ha.1 ha.2.1
      (hPolar s hs).1 (hPolar s hs).2).symm
  have hCaps (s:ℝ)(hs:s∈Icc (0:ℝ) S):
      |A s-1|≤1/16 ∧ |U s|≤1/16 ∧ |V s|≤1/16 ∧ ‖ξ s‖≤1/16 := by
    obtain ⟨hUEq,hVEq,hA,hU,hV,hξ,_⟩ := SourceQuietChartPaths.coordinates (hBox s hs)
    exact ⟨hA,by rwa [hUEq] at hU,by rwa [hVEq] at hV,hξ⟩
  have hp (s:ℝ)(hs:s∈Icc (0:ℝ) S):(A s,U s,V s)∈smallSaddleBox := by
    obtain ⟨hA,hU,hV,_⟩ := hCaps s hs
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp hA).1,(abs_le.mp hA).2,(abs_le.mp hU).1,(abs_le.mp hU).2,
        (abs_le.mp hV).1,(abs_le.mp hV).2]
  have hCoords := SourceShapePathRegularity.coordinates_ac hγAC A U V θ ξ
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).1)
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).2.1)
    (fun s hs=>(hCaps s (by simpa only [uIcc_of_le hS.le] using hs)).2.2.1)
    (fun s hs=>hChart s (by simpa only [uIcc_of_le hS.le] using hs))
  let R := fun s=>θ s+s-PhasePrimitive.P (U s)
  let cost := fun s=>|A s-1|+|V s|+‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
    (4*Cvar*(8192+256))*(Scales.eta q L n)^2
  have hPCont : ContDiffOn ℝ 1 PhasePrimitive.P (Ioi (-1:ℝ)) :=
    PhasePrimitive.contDiffOn_P.of_le (by simp)
  have hRange : MapsTo U (uIcc (0:ℝ) S) (Ioi (-1:ℝ)) := by
    intro t ht
    have hh := (hCaps t (by simpa only [uIcc_of_le hS.le] using ht)).2.1
    change -1<U t
    linarith only [(abs_le.mp hh).1]
  have hUAC : AbsolutelyContinuousOnInterval U 0 S := hCoords.2.1
  have hPAC : AbsolutelyContinuousOnInterval (fun s=>PhasePrimitive.P (U s)) 0 S :=
    LocalACScalarComposition.comp_contDiffOn (γ:=U) (φ:=PhasePrimitive.P) (U:=Ioi (-1:ℝ))
      (a:=0) (b:=S) hUAC isOpen_Ioi hPCont hRange
  have hRAC : AbsolutelyContinuousOnInterval R 0 S := by
    have hId : AbsolutelyContinuousOnInterval (fun s:ℝ=>s) 0 S :=
      (contDiff_id : ContDiff ℝ 1 (fun s:ℝ=>s)).contDiffOn.absolutelyContinuousOnInterval
    exact (hθAC.add hId).sub hPAC
  have hRI : IntervalIntegrable (fun s=>|deriv R s|) volume 0 S := by
    simpa only [Real.norm_eq_abs] using hRAC.intervalIntegrable_deriv.norm
  have hγC : ContinuousOn γ (Icc (0:ℝ) S) := by
    simpa only [uIcc_of_le hS.le] using! hγAC.continuousOn
  have hξC : ContinuousOn ξ (Icc (0:ℝ) S) := hγC.snd
  have hAC : ContinuousOn A (Icc (0:ℝ) S) := by
    simpa only [uIcc_of_le hS.le] using! hCoords.1.continuousOn
  have hVC : ContinuousOn V (Icc (0:ℝ) S) := by
    simpa only [uIcc_of_le hS.le] using! hCoords.2.2.continuousOn
  have hCostC : ContinuousOn cost (Icc (0:ℝ) S) := by
    exact (((((hAC.sub continuousOn_const).abs.add
      hVC.abs).add (hξC.norm.pow 2)).add continuousOn_const).add continuousOn_const)
  have hCostI : IntervalIntegrable cost volume 0 S := hCostC.intervalIntegrable_of_Icc hS.le
  have hε (j:Fin 4):|strength j|=1 := by fin_cases j <;> norm_num [strength]
  have hSpatial := HierarchyNormalizedSourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
    0 S (by norm_num) hS.le hEnd.le
  have hh3 : (Scales.h L)^3≤1 := by
    apply pow_le_one₀ (Scales.h_pos L).le
    rw [Scales.h,Real.exp_le_one_iff]
    linarith only [Scales.L_pos_of_log_eight_le hL]
  have hDeriv (s:ℝ)(hs:s∈Ioo (0:ℝ) S):|deriv R s|≤Cphase*cost s := by
    have hsC := Ioo_subset_Icc_self hs
    have ht := hTime s hsC
    let p : Parameters := ((A s,U s,V s),(θ s,ξ s))
    have hsep (i j:Fin 4)(hij:j≠i):(1/2:ℝ)≤‖y s i-y s j‖ := by
      have hrec := OffsetErrors.configuration_reconstruction (y s)
      have hi := congrFun hrec i
      have hj := congrFun hrec j
      have hChart0 : CenteredChart.axesCLM (y s)=inverseTuple ((A s,U s,V s),(θ s,ξ s)) := hChart s hsC
      rw [hChart0] at hi hj
      change _+CenteredGeometry.configuration _ _ _ _ _ i=_ at hi
      change _+CenteredGeometry.configuration _ _ _ _ _ j=_ at hj
      rw [←hi,←hj]
      simp only [add_sub_add_left_eq_sub]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hCaps s hsC).1
        (hCaps s hsC).2.1 (hCaps s hsC).2.2.1 (hCaps s hsC).2.2.2).2.2 i j hij.symm
    obtain ⟨_,hy,v,hLocal,hCorr,hBound⟩ := hPoint hT hq hL hScale hδ hδmax hnN hS.le (by norm_num) hEnd.le
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
      s hs (Z (time 0 τ s)) (hcarrier _ ht) (hCenters _ ht) r (1/2) hr (by norm_num)
      (by norm_num at hrmax ⊢;exact hrmax) hMargin (hSupp s hsC) hsep
      (θ s) p (hp s hsC) (by simp only [p,sub_self,abs_zero];positivity)
      (hCaps s hsC).2.2.2 (hChart s hsC)
    have hγJ : HasDerivAt γ
        (CenteredChart.axesCLM (fun j=>centroidRate (ν j) (velocity 0 τ d (fun t=>canonicalVelocity (Ω t))) s)) s :=
      CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt s hy
    have hzJ : HasDerivAt (fun t=>(γ t).1.1) _ s := hγJ.fst.fst
    have hwJ : HasDerivAt (fun t=>(γ t).1.2) _ s := hγJ.fst.snd
    have hPhys : γ s∈LocalChart.physicalDomain (θ s) := by
      rw [hChart s hsC]
      exact LocalChart.inverseTuple_mem_physicalDomain (θ s) p
        (LocalChart.source_box_mem_parameterDomain (θ s) p (hp s hsC)
          (by simp only [p,sub_self,abs_zero];positivity))
    have hF := LocalChart.physical_subset_forwardDomain (θ s) hPhys
    have hα := ForwardChart.hasDerivAt_normalizedAngle hzJ hF.2.1
    have hβ := ForwardChart.hasDerivAt_normalizedAngle hwJ hF.2.2
    have hRaw := (hα.add hβ).div_const 2
    change HasDerivAt (fun z=>ForwardChart.meanAngle (θ s) (γ z).1.1 (γ z).1.2) _ s at hRaw
    have hEq := hRaw.unique hLocal.snd.fst
    have hθJ := hθJet s hs
    change HasDerivAt θ (((deriv (fun t=>(γ t).1.1) s/(γ s).1.1).im+
      (deriv (fun t=>(γ t).1.2) s/(γ s).1.2).im)/2) s at hθJ
    rw [hzJ.deriv,hwJ.deriv,hEq] at hθJ
    have hUJ : HasDerivAt U v.1.2.1 s := hLocal.fst.snd.fst
    have hPJ := (PhasePrimitive.hasDerivAt_P (u:=U s)
      (by linarith [(abs_le.mp (hCaps s hsC).2.1).1])).comp s hUJ
    have hRJ : HasDerivAt R (v.2.1+1-PhasePrimitive.integrand (U s)*v.1.2.1) s := by
      simpa only [R,Function.comp_def,Pi.add_apply,Pi.sub_apply,id_eq] using! (hθJ.add (hasDerivAt_id s)).sub hPJ
    rw [hRJ.deriv]
    have hProb (j:Fin 4) := ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hMoment (j:Fin 4) := SourceProbabilityMoments.variance_and_twentyFourth hd
      ((Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ ht).1)
      (hcarrier _ ht n hnN j) (hProb j).2.1
    have hVar : (∑j,CorrectedEnergyStatic.variance (ν j s))≤4*Cvar*(Scales.eta q L n)^2 := by
      have heq : (∑j,CorrectedEnergyStatic.variance (ν j s))=d⁻¹^2*(∑j,CorrectedEnergyStatic.variance (μ n j (time 0 τ s))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (hMoment j).2.2.1
      rw [heq]
      calc
        _≤d⁻¹^2*(4*Cvar*(Scales.a q L n)^2) := mul_le_mul_of_nonneg_left (hVariance _ ht) (sq_nonneg _)
        _=_ := by dsimp only [Scales.a,d];field_simp [Scales.d_pos q L n |>.ne']
    have hVar0 : 0≤∑j,CorrectedEnergyStatic.variance (ν j s) := Finset.sum_nonneg fun j _=>(hMoment j).2.2.2.2.1
    have hH := ((hSpatial s hsC).2.2.2.2.2).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh3 (by norm_num : (0:ℝ)≤256))
    have hVE : (1024/(1/2:ℝ)^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν)
        (ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω t)))) s)*
        (∑j,CorrectedEnergyStatic.variance (ν j s)) ≤ (4*Cvar*(8192+256))*(Scales.eta q L n)^2 := by
      calc
        _≤(8192+256)*(∑j,CorrectedEnergyStatic.variance (ν j s)) := by
          apply mul_le_mul_of_nonneg_right _ hVar0
          norm_num
          linarith only [hH]
        _≤(8192+256)*(4*Cvar*(Scales.eta q L n)^2) := mul_le_mul_of_nonneg_left hVar (by norm_num)
        _=_ := by ring
    exact hBound.trans (mul_le_mul_of_nonneg_left (by dsimp only [cost];linarith only [hVE]) hCphase.le)
  refine ⟨θ,hθAC,hθC,hθ0,hChart,hCoords.2.1,hRAC,hRI,hCostI,hDeriv,?_⟩
  intro s hs
  have hsub : uIcc (0:ℝ) s⊆uIcc (0:ℝ) S := by
    simpa only [uIcc_of_le hs.1,uIcc_of_le hS.le] using Icc_subset_Icc le_rfl hs.2
  have hD : ∀ᵐv∂(volume:Measure ℝ).restrict (Icc 0 S),|deriv R v|≤Cphase*cost v := by
    have hh : ∀ᵐv∂(volume:Measure ℝ).restrict (Ioo 0 S),|deriv R v|≤Cphase*cost v :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun v hv=>hDeriv v hv)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hIneq := intervalIntegral.integral_mono_ae_restrict hs.1 (hRI.mono_set hsub)
    ((hCostI.mono_set hsub).const_mul Cphase)
    (hD.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hs.2) le_rfl)))
  rw [intervalIntegral.integral_const_mul] at hIneq
  refine ⟨hIneq,?_⟩
  rw [←(hRAC.mono hsub).integral_deriv_eq_sub,←Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans (by simpa only [Real.norm_eq_abs] using hIneq)

end EulerLean.Patch.OriginalReceiverPhaseCorrection
