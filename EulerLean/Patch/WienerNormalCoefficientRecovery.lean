/-
Recover the actual reduced coefficient equation from the constructed
physical normal contour jets, sourcePDF82--87. Local high/reality germs
suffice; no all-time extension constraints are inserted. True area-chart
chain rules recover the original coefficient derivative. The bounded
angular evaluation of the SAME real radius path has a genuine complex
jet; uniqueness identifies it with the physical normal rate. Actual
absolute coefficient summability precedes Fourier recovery, giving the
FULL reduced original equation, including its true zero low modes.
No assigned coefficient ODE, reconstructed rate or PDE oracle is assumed.

The final source-only local coefficient factory invokes the existing
ClosedNormalEvolution ONCE and retains those SAME selected g/c. It derives
the actual coefficient jets from the constructed normal jets. Connecting
this producer to physical transport/material derivative estimates must
retain the same witnesses; separately chosen factory witnesses cannot
be mixed. Uniform lifetime, nonlinear energy application and proportional
same-disk estimates remain separate obligations of full Lemma3.4.
-/
import EulerLean.Patch.WienerNormalTimeIdentification
import EulerLean.Patch.WienerClosedNormalEvolution

noncomputable section
namespace EulerLean.Patch.WienerNormalCoefficientRecovery
open Set Filter MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerAreaChartGeometry WienerAreaChartRegularity WienerChartProfileConvergence
open WienerAreaChartAnalytic WienerAreaTangentUniqueness FourierAngularDerivative FourierRadialConstraints
open scoped Topology
local notation "E" => Space ℤ
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩

theorem high_area_derivative {ρ:ℝ} (hρ:0≤ρ) {g:ℝ→E} {g':E} {t:ℝ}
    (hD:HasDerivAt g g' t) (hg:‖g t‖<1/64) (hHigh:∀ᶠs in 𝓝 t,low (g s)=0):
    let r:=radialState hρ (g t)
    let a:=shapeDifferential hρ (WienerAreaChart.coordinate hρ (g t))
      (fderiv ℂ (WienerAreaChart.coordinate hρ) (g t) g')
    high (areaDifferential hρ r a)=g' := by
  have hR:=WienerAreaChartAnalytic.hasDerivAt_radialState hρ hD hg
  have hA:=((hasFDerivAt_physicalArea hρ (radialState hρ (g t))).restrictScalars ℝ).comp_hasDerivAt t hR
  have hH:=(high.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hA
  have hn:∀ᶠs in 𝓝 t,‖g s‖≤1/64:=
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hg |> hD.continuousAt.tendsto.eventually).mono
      (fun _ h=>h.le)
  have he:(fun s=>high (physicalArea hρ (radialState hρ (g s))))=ᶠ[𝓝 t]g:=by
    filter_upwards [hn,hHigh] with s hs hh
    exact highArea_radialState hρ (g s) hs hh
  exact hH.unique (hD.congr_of_eventuallyEq he)

theorem radial_jet_of_real_radius {ρ:ℝ} (hρ:0≤ρ) {g:ℝ→E} {g':E} {t v:ℝ}
    (hD:HasDerivAt g g' t) (hg:‖g t‖<1/64)
    (hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s) (θ:ℝ)
    (hRadius:HasDerivAt (fun s=>WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (g s)) θ) v t):
    let a:=shapeDifferential hρ (WienerAreaChart.coordinate hρ (g t))
      (fderiv ℂ (WienerAreaChart.coordinate hρ) (g t) g')
    angular (coefficients (weight ρ 1) a) θ=(v:ℂ) := by
  let L:=WienerAngularEvaluation.evaluation (weight ρ 1) (one_le_weight hρ 1) (θ:AddCircle (2*Real.pi))
  have hR:=WienerAreaChartAnalytic.hasDerivAt_radialState hρ hD hg
  have hEval:=(L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
  have hRaw:=hEval.const_add (1:ℂ)
  have hn:∀ᶠs in 𝓝 t,‖g s‖≤1/64:=
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hg |> hD.continuousAt.tendsto.eventually).mono
      (fun _ h=>h.le)
  have he:(fun s=>(WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (g s)) θ:ℂ))=ᶠ[𝓝 t]
      (fun s=>(1:ℂ)+L (radialState hρ (g s))):=by
    filter_upwards [hn,hReal] with s hs hr
    have hf:=radial_first_order hρ (g s) hs
    have hplain:=(CircularLogSeriesVelocity.summability_of_weighted hρ hf.1).1
    exact profile_complex hplain (radial_reality hρ (g s) hs hr) θ
  exact (hRaw.congr_of_eventuallyEq he).unique hRadius.ofReal_comp

theorem coefficient_equation {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4)
    {g:ℝ→E} {g':E} {t:ℝ} (hD:HasDerivAt g g' t) (hg:‖g t‖<1/64)
    (hHigh:∀ᶠs in 𝓝 t,low (g s)=0)
    (hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g t) m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4) (ε:ℝ)
    (hNormal:∀θ:ℝ,HasDerivAt (fun s=>WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (g s)) θ)
      (inner ℝ
        (RadialNormalProjection.normal (profile (radialCoefficients hρ (g t)) θ)
          (deriv (profile (radialCoefficients hρ (g t))) θ) (kernelCircle 1 θ))
        (RadialCanonicalFlux.velocity ε (profile (radialCoefficients hρ (g t)))
          (RadialDomain.contour (profile (radialCoefficients hρ (g t))) θ)+
          η • V (b+η • RadialDomain.contour (profile (radialCoefficients hρ (g t))) θ)-
          RadialExteriorOperator.mean η V b (radialCoefficients hρ (g t)))) t):
    ∀m:ℤ,HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
      (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
        WienerSourceNormalRate.forcing hρ η V b (g t) m else 0) t := by
  have hgl:low (g t)=0:=hHigh.self_of_nhds
  have hgr:WienerReality.reality (g t)=g t:=hReal.self_of_nhds
  obtain ⟨k,hk,_,hK⟩:=WienerPhysicalHighRate.source_high_rate hρ hρmax (g t) hg.le hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε
  let r:=radialState hρ (g t)
  let a:=shapeDifferential hρ (WienerAreaChart.coordinate hρ (g t))
    (fderiv ℂ (WienerAreaChart.coordinate hρ) (g t) g')
  have hVal:∀θ:ℝ,angular (coefficients (weight ρ 1) a) θ=angular (coefficients (weight ρ 1) k) θ:=by
    intro θ
    rw [hk]
    exact (radial_jet_of_real_radius hρ hD hg hReal θ (hNormal θ)).trans
      ((WienerSourceNormalRate.source_properties hρ hρmax (g t) hg.le hgl hgr hg2
        hS hV hdiv hcurl hR hball hA hη hηR ε).2.2 θ).symm
  have ha:a=k:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    have he:(FourierReconstruction.reconstruct (coefficients (weight ρ 1) a):AddCircle (2*Real.pi)→ℂ)=
        FourierReconstruction.reconstruct (coefficients (weight ρ 1) k):=by
      funext θ
      obtain ⟨s,rfl⟩:=QuotientAddGroup.mk_surjective θ
      exact hVal s
    funext m
    have hh:=congrArg (fun f:AddCircle (2*Real.pi)→ℂ=>fourierCoeff f m) he
    rw [FourierReconstruction.fourierCoeff_reconstruct
      (WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) a),
      FourierReconstruction.fourierCoeff_reconstruct
      (WeightedWienerLaws.summable_norm_coefficients _ (one_le_weight hρ 1) k)] at hh
    exact hh
  have hHighA:=high_area_derivative hρ hD hg hHigh
  change high (areaDifferential hρ r a)=g' at hHighA
  rw [ha] at hHighA
  intro m
  have hm:coefficients (weight ρ 1) g' m=
      if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g t)) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε (g t) m+
        WienerSourceNormalRate.forcing hρ η V b (g t) m else 0:=by
    rw [←hHighA]
    exact hK m
  have hd:=((WeightedWienerSpace.coefficientCLM (weight ρ 1) m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hD
  change HasDerivAt (fun s=>coefficients (weight ρ 1) (g s) m)
    (coefficients (weight ρ 1) g' m) t at hd
  rw [hm] at hd
  exact hd

theorem exists_local_coefficient_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S) {V:ℝ→Plane→Plane}
    (hV:ContinuousOn (Function.uncurry V) (Icc 0 Ptime ×ˢ S))
    (hDV:∀t∈Icc 0 Ptime,DifferentiableOn ℝ (V t) S)
    (hdiv:∀t∈Icc 0 Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hcurl:∀t∈Icc 0 Ptime,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η:ℝ} (hr:0<r) (hR:0<R) (hA:0≤A)
    (hballs:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hBound:∀t∈Icc 0 Ptime,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ∃T>0,η^2*T≤Ptime ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>weight (1/256) 2 m*‖coefficients (weight (1/256) 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
        (radialCoefficients (by norm_num:0≤(1/256:ℝ)) (g t))) t) ∧
      ∀t∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun s=>coefficients (weight (1/256) 1) (g s) m)
        (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight (1/256) 1) (g t)) m+
          ChartAreaNormalRemainder.reducedCoefficients (by norm_num:0≤(1/256:ℝ)) ε (g t) m+
          WienerSourceNormalRate.forcing (by norm_num:0≤(1/256:ℝ)) η (V (η^2*t)) (c t) (g t) m else 0) t := by
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,_,hg0,hc0,hGood,hNormal⟩:=
    WienerClosedNormalEvolution.exists_local_evolution ε hPtime hS hconv hV hDV hdiv hcurl
      hr hR hA hballs hBound hη hηR
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,(fun t ht=>(hNormal t ht).1),?_⟩
  intro t ht
  have hgt:HasDerivAt g (deriv g t) t:=
    ((hgC1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hHigh:∀ᶠs in 𝓝 t,low (g s)=0:=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hGood s (Ioo_subset_Icc_self hs)).2.1
  have hReal:∀ᶠs in 𝓝 t,WienerReality.reality (g s)=g s:=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hGood s (Ioo_subset_Icc_self hs)).1
  have htime:η^2*t∈Icc (0:ℝ) Ptime:=
    ⟨mul_nonneg (sq_nonneg η) ht.1.le,(mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg η)).trans hTP⟩
  have hball:Metric.closedBall (c t) R⊆S:=hballs _ (by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (hGood t (Ioo_subset_Icc_self ht)).2.2.2.2.le)
  exact coefficient_equation (by norm_num:0≤(1/256:ℝ)) (by norm_num) hgt
    ((hGood t (Ioo_subset_Icc_self ht)).2.2.1.trans_lt (by norm_num)) hHigh hReal
    (hGood t (Ioo_subset_Icc_self ht)).2.2.2.1 hS (hDV _ htime) (hdiv _ htime) (hcurl _ htime)
    hR hball (fun x hx=>hBound _ htime _ (hball (Metric.sphere_subset_closedBall hx))) hη hηR ε
    (hNormal t ht).2

end EulerLean.Patch.WienerNormalCoefficientRecovery
