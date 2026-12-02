import EulerLean.Patch.HierarchySourceDefectIntegrabilityC1

/-!
# Genuine whole-slab source-defect prefix integration

Source PDF p.34, (4.8)--(4.9). The actual qualitative transport producer
is called first: literal W L1, actual shape C0, actual normalized H C0
and actual total variance C0 are DERIVED from original flow/initial data
and explicitly whole-slab stopped chart/separation/carriers. Their
product is genuinely integrable before the actual pointwise defect
estimate is integrated on EACH prefix. The source physical factor
256*tau*h^beta*sigma is retained without replacing it by a coarser bound.

The right side retains ACTUAL shape and variance-error integrals. No W
budget, coordinate/moment/integrand measurability, concentration cap,
future history, phase choice, endpoint jet or time-infinity is an input.
This does not assert the final numerical source allowance. S=T/tau and
tin=0; later stages require genuine restriction/restart separately.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceDefectIntegralC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology NNReal

/-- Original transport gives literal W L1 and every honest normalized prefix bound. -/
theorem prefix_bound {T q L δ r ell : ℝ} (hT : 0 < T) (hq : 3≤q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0<r) (hell : 0<ell) (hrl : r≤ell/8)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0:ℝ) T))
    (hcarrier : ∀ t∈Icc (0:ℝ) T, ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t∈Icc (0:ℝ) T, ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (A0 U0 V0 θ : ℝ → ℝ) (ξ : ℝ → Plane)
    (hA : ∀ t∈Icc (0:ℝ) T, |A0 t-1|≤1/16)
    (hU : ∀ t∈Icc (0:ℝ) T, |U0 t|≤1/16)
    (hV : ∀ t∈Icc (0:ℝ) T, |V0 t|≤1/16)
    (hξ : ∀ t∈Icc (0:ℝ) T, ‖ξ t‖≤1/16)
    (hchart : ∀ t∈Icc (0:ℝ) T, CenteredChart.axesCLM
      (fun j=> (Scales.d q L n)⁻¹ • centers (μ n) j t)=
        FullChartSmooth.inverseTuple ((A0 t,U0 t,V0 t),(θ t,ξ t)))
    (hsep : ∀ t∈Icc (0:ℝ) T, ∀ i j, j≠i → ell≤
      ‖(Scales.d q L n)⁻¹ • centers (μ n) i t-(Scales.d q L n)⁻¹ • centers (μ n) j t‖) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
    let shape:=fun s=>|U0 (time 0 τ s)|+|V0 (time 0 τ s)|+‖ξ (time 0 τ s)‖
    let error:=fun s=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
      ∑ j,CorrectedEnergyStatic.variance (ν j s)
    (∀ s∈Icc (0:ℝ) S, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.ball (centers ν j s) r → ν j s x=0) →
    Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable shape ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable error ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S, (∫ s in 0..σ,Wn s)≤
        HierarchySourceDefectBoundC1.shapeConstant*(∫ s in 0..σ,shape s)+
        256*τ*Scales.h L^Scales.beta q*σ+(∫ s in 0..σ,error s) := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
  let shape:=fun s=>|U0 (time 0 τ s)|+|V0 (time 0 τ s)|+‖ξ (time 0 τ s)‖
  let error:=fun s=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
    ∑ j,CorrectedEnergyStatic.variance (ν j s)
  intro hSupp
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0<S:=div_pos hT hτ
  have hEnd : 0+τ*S≤T:=by dsimp only [S];rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  obtain ⟨hWI,hShapeC,hHC,hVC⟩:=HierarchySourceDefectIntegrabilityC1.qualitative hT hL hδ hδmax hr hell
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hZ hcarrier hCenters
    A0 U0 V0 θ ξ hA hU hV hchart hsep
  have hErrorC : ContinuousOn error (Icc (0:ℝ) S):=(continuousOn_const.add hHC).mul hVC
  have hShapeI : Integrable shape ((volume:Measure ℝ).restrict (Icc 0 S)):=
    hShapeC.integrableOn_compact isCompact_Icc
  have hErrorI : Integrable error ((volume:Measure ℝ).restrict (Icc 0 S)):=
    hErrorC.integrableOn_compact isCompact_Icc
  have hCent (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=d⁻¹ • centers (μ n) j (time 0 τ s):=
    ((SourceNormalizedCentroidC1.source_data hT hd hτ hS.le (by norm_num) hEnd hflow hΩtr hΩ1 hΩTop
      (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hc n hnN j) (hμ n hnN j)).2.2.1 s hs).2.2
  let G:=fun s=>HierarchySourceDefectBoundC1.shapeConstant*shape s+256*τ*Scales.h L^Scales.beta q+error s
  have hBound (s:ℝ) (hs:s∈Ioo (0:ℝ) S) : Wn s≤G s:=by
    have hsC:=Ioo_subset_Icc_self hs
    have ht:=hTime s hsC
    have hSepN (i j:Fin 4) (hij:j≠i) : ell≤‖centers ν i s-centers ν j s‖:=by
      rw [hCent s hsC i,hCent s hsC j]
      exact hsep _ ht i j hij
    have hChartN : CenteredChart.axesCLM (fun j=>centers ν j s)=
        FullChartSmooth.inverseTuple ((A0 (time 0 τ s),U0 (time 0 τ s),V0 (time 0 τ s)),
          (θ (time 0 τ s),ξ (time 0 τ s))):=by
      have heq : (fun j=>centers ν j s)=(fun j=>d⁻¹ • centers (μ n) j (time 0 τ s)):=funext (hCent s hsC)
      rw [heq]
      exact hchart _ ht
    have hh:=HierarchySourceDefectBoundC1.defect_bound (S:=S) (tin:=0) hT hq hL hScale hδ hδmax hnN hS.le
      (by norm_num) hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
      s hs (Z (time 0 τ s)) (hcarrier _ ht) (hCenters _ ht) r ell hr hell hrl hMargin
      (hSupp s hsC) hSepN (A0 (time 0 τ s)) (U0 (time 0 τ s)) (V0 (time 0 τ s))
      (θ (time 0 τ s)) (ξ (time 0 τ s)) (hA _ ht) (hU _ ht) (hV _ ht) (hξ _ ht) hChartN
    exact hh.2.2
  have hAE : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Icc 0 S)),Wn s≤G s:=by
    have hh : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),Wn s≤G s:=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hBound s hs)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  refine ⟨hWI,hShapeI,hErrorI,?_⟩
  intro σ hσ
  have hsub : Icc (0:ℝ) σ⊆Icc 0 S:=Icc_subset_Icc le_rfl hσ.2
  have hWS : IntervalIntegrable Wn volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (Integrable.mono_measure hWI (Measure.restrict_mono hsub le_rfl))
  have hSS : IntervalIntegrable shape volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (Integrable.mono_measure hShapeI (Measure.restrict_mono hsub le_rfl))
  have hES : IntervalIntegrable error volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (Integrable.mono_measure hErrorI (Measure.restrict_mono hsub le_rfl))
  have hGS : IntervalIntegrable G volume 0 σ:=
    ((hSS.const_mul _).add intervalIntegrable_const).add hES
  have hLe:=intervalIntegral.integral_mono_ae_restrict hσ.1 hWS hGS
    (hAE.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  calc
    _ ≤ ∫ s in 0..σ,G s:=hLe
    _ = _:=by
      dsimp only [G]
      rw [intervalIntegral.integral_add ((hSS.const_mul _).add intervalIntegrable_const) hES,
        intervalIntegral.integral_add (hSS.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
      simp only [sub_zero,smul_eq_mul]
      ring

end EulerLean.Patch.HierarchySourceDefectIntegralC1
