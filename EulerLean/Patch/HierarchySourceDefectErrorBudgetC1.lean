import EulerLean.Patch.HierarchySourceDefectIntegralC1
import EulerLean.Patch.HierarchySourceMidpointScaleC1
import EulerLean.Patch.SourceNormalizedMidpointC1
import EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds

/-!
# Actual offset and variance-error source-defect prefix costs

Source PDF pp.33--34,(4.6)--(4.9). SAME original canonical/tag transports,
original translated zero-offset source disks and honest WHOLE stopped
geometry/physical variance derive the actual offset and variance-error
integral costs. Genuine original-flow qualitative integrability precedes
all prefix monotonicity. The source clock S=T/tau and every prefix stay
unchanged. Actual |U| and |V| integrals are retained; no full numerical W
allowance, future confinement, phase rechoice or time-infinity is claimed.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceDefectErrorBudgetC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology NNReal

private theorem offset_clock_eq (q L : ℝ) (n : ℕ) :
    (Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))/Scales.tau q L n=
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q) := by
  rw [Scales.tau_eq_exp]
  simp only [Scales.h,div_eq_mul_inv,←Real.exp_neg]
  simp_rw [Scales.ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_add]
  congr 1
  unfold Scales.beta
  ring

/-- Actual transported source data give both error costs before a W prefix comparison. -/
theorem prefix_bounds {T q L δ r Cvar : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3≤q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0<r) (hrmax : r≤1/16) (hCvar : 0≤Cvar)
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
    (hsep : ∀ t∈Icc (0:ℝ) T, ∀ i j, j≠i → (1/2:ℝ)≤
      ‖(Scales.d q L n)⁻¹ • centers (μ n) i t-(Scales.d q L n)⁻¹ • centers (μ n) j t‖)
    (hRadius : ∀ t∈Icc (0:ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*Scales.d q L n)
    (hVariance : ∀ t∈Icc (0:ℝ) T, (∑ j,CorrectedEnergyStatic.variance (μ n j t))≤
      4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit Vinit θinit : ℝ)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • Vortex.CenteredGeometry.configuration 1 Uinit Vinit θinit 0 i)) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
    let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
    let error:=fun s=>(8192+Hn s)*∑ j,CorrectedEnergyStatic.variance (ν j s)
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀ s∈Icc (0:ℝ) S, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.ball (centers ν j s) r → ν j s x=0) →
    Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>|U0 (time 0 τ s)|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>|V0 (time 0 τ s)|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>‖ξ (time 0 τ s)‖) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable error ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S,
        (∫ s in 0..σ,‖ξ (time 0 τ s)‖)≤Xbudget ∧
        (∫ s in 0..σ,error s)≤Ebudget*σ ∧
        (∫ s in 0..σ,error s)≤Ebudget/τ ∧
        (∫ s in 0..σ,Wn s)≤HierarchySourceDefectBoundC1.shapeConstant*
          ((∫ s in 0..σ,|U0 (time 0 τ s)|)+(∫ s in 0..σ,|V0 (time 0 τ s)|)+Xbudget)+
          256*Scales.h L^Scales.beta q*T+Ebudget/τ := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  let error:=fun s=>(8192+Hn s)*∑ j,CorrectedEnergyStatic.variance (ν j s)
  let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
    Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
  let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
  intro hSupp
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0<S:=div_pos hT hτ
  have hEnd : 0+τ*S≤T:=by dsimp only [S];rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hP:=HierarchySourceDefectIntegralC1.prefix_bound hT hq hL hScale hδ hδmax hr
    (by norm_num : (0:ℝ)<1/2) (by convert hrmax using 1; norm_num) hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hc hμ hZ hcarrier hCenters A0 U0 V0 θ ξ hA hU hV hξ hchart hsep hSupp
  norm_num only [show (1024:ℝ)/(1/2)^3=8192 by norm_num] at hP
  have hEI : Integrable error ((volume:Measure ℝ).restrict (Icc 0 S)):=hP.2.2.1
  have hb (j:Fin 4) : ContinuousOn (centers (μ n) j) (Icc (0:ℝ) T):=
    (CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr n hnN j)
      (memLp_one_iff_integrable.mp (h1 n hnN j)) (hc n hnN j) (hμ n hnN j)).2.1.continuousOn.mono Icc_subset_uIcc
  have hbn : ContinuousOn (fun t j=>d⁻¹ • centers (μ n) j t) (Icc (0:ℝ) T):=
    continuousOn_pi.mpr (fun j=>(hb j).const_smul d⁻¹)
  have hCoords:=SourceShapePathContinuity.continuous_coordinates _ A0 U0 V0 θ ξ hbn hA hU hV hchart
  have hTimeC : ContinuousOn (fun s=>time 0 τ s) (Icc (0:ℝ) S):=by dsimp only [time];fun_prop
  have hUI : Integrable (fun s=>|U0 (time 0 τ s)|) ((volume:Measure ℝ).restrict (Icc 0 S)):=
    ((hCoords.2.1.comp hTimeC hTime).abs).integrableOn_compact isCompact_Icc
  have hVI : Integrable (fun s=>|V0 (time 0 τ s)|) ((volume:Measure ℝ).restrict (Icc 0 S)):=
    ((hCoords.2.2.1.comp hTimeC hTime).abs).integrableOn_compact isCompact_Icc
  have hXI : Integrable (fun s=>‖ξ (time 0 τ s)‖) ((volume:Measure ℝ).restrict (Icc 0 S)):=
    ((hCoords.2.2.2.comp hTimeC hTime).norm).integrableOn_compact isCompact_Icc
  have hMid:=HierarchySourceMidpointScaleC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hc n hnN) (hμ n hnN) _
    hcarrier hCenters hRadius hVariance C 1 Uinit Vinit θinit hDisk
  have hX (s:ℝ) (hs:s∈Icc (0:ℝ) S) : ‖ξ (time 0 τ s)‖≤
      HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^(Scales.beta q+1)*
        Scales.R L n^(5*Scales.alpha q):=by
    have hh:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN)
      (hTime s hs) (fun _=>Z (time 0 τ s)+(Scales.R L n:Plane))
      (fun _=>δ*Scales.R L n) (hcarrier _ (hTime s hs) n hnN)
    have hOff : ξ (time 0 τ s)=(CenteredChart.axesCLM (fun j=>centers ν j s)).2:=by
      have hcN (j:Fin 4) := (hh.1 j).2.2
      rw [show (fun j=>centers ν j s)=(fun j=>d⁻¹ • centers (μ n) j (time 0 τ s)) from funext hcN,
        hchart _ (hTime s hs)]
      rfl
    rw [hOff,hh.2.2.2.1]
    exact (hMid _ (hTime s hs)).2.1
  have hH:=HierarchyNormalizedSourceSpatialBounds.norm_bounds hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength (by intro j;fin_cases j <;> norm_num [strength]) hZ hflow hΩtr μ μ₀
    htr hInit h1 hTop hpos hmass hcarrier hCenters 0 S (by norm_num) hS.le hEnd
  have hhLe : Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];exact neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le
  have hHB (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Hn s≤256:=
    ((hH s hs).2.2.2.2.2).trans (by nlinarith [(pow_le_one₀ (Scales.h_pos L).le hhLe : (Scales.h L)^3≤1)])
  have hVar (s:ℝ) (hs:s∈Icc (0:ℝ) S) :
      (∑ j,CorrectedEnergyStatic.variance (ν j s))≤4*Cvar*(Scales.eta q L n)^2:=by
    have hEach (j:Fin 4) : CorrectedEnergyStatic.variance (ν j s)=
        (d⁻¹)^2*CorrectedEnergyStatic.variance (μ n j (time 0 τ s)):=by
      have hTopNow:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
        (hTop n hnN j) _ (hTime s hs)).1
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ (hTime s hs))
        (htr n hnN j _ (hTime s hs)) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
      exact (SourceProbabilityMoments.variance_and_twentyFourth hd hTopNow
        (hcarrier _ (hTime s hs) n hnN j) hp.2.1).2.2.1
    simp_rw [hEach]
    rw [←Finset.mul_sum]
    calc
      _ ≤ (d⁻¹)^2*(4*Cvar*(Scales.a q L n)^2):=
        mul_le_mul_of_nonneg_left (hVariance _ (hTime s hs)) (sq_nonneg _)
      _ = _:=by change (d⁻¹)^2*(4*Cvar*(d*Scales.eta q L n)^2)=_;field_simp
  have hEB (s:ℝ) (hs:s∈Icc (0:ℝ) S) : error s≤Ebudget:=by
    have hVar0 : 0≤∑ j,CorrectedEnergyStatic.variance (ν j s):=by
      apply Finset.sum_nonneg
      intro j _
      have hTopNow:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
        (hTop n hnN j) _ (hTime s hs)).1
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ (hTime s hs))
        (htr n hnN j _ (hTime s hs)) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
      exact (SourceProbabilityMoments.variance_and_twentyFourth hd hTopNow
        (hcarrier _ (hTime s hs) n hnN j) hp.2.1).2.2.2.2.1
    calc
      _ ≤ (8192+256)*(∑ j,CorrectedEnergyStatic.variance (ν j s)):=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (hHB s hs)) hVar0
      _ ≤ (8192+256)*(4*Cvar*(Scales.eta q L n)^2):=
        mul_le_mul_of_nonneg_left (hVar s hs) (by norm_num)
      _ = Ebudget:=by dsimp only [Ebudget];ring
  have hE0 : 0≤Ebudget:=by dsimp only [Ebudget];positivity
  have hXB0 : 0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q):=
    (norm_nonneg (ξ (time 0 τ 0))).trans (hX 0 ⟨le_rfl,hS.le⟩)
  refine ⟨hP.1,hUI,hVI,hXI,hEI,?_⟩
  intro σ hσ
  have hSub : Icc (0:ℝ) σ⊆Icc 0 S:=Icc_subset_Icc le_rfl hσ.2
  have hInt {f:ℝ→ℝ} (hf:Integrable f ((volume:Measure ℝ).restrict (Icc 0 S))) :
      IntervalIntegrable f volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (Integrable.mono_measure hf (Measure.restrict_mono hSub le_rfl))
  have hXp : (∫ s in 0..σ,‖ξ (time 0 τ s)‖)≤Xbudget:=by
    have hh:=intervalIntegral.integral_mono_on hσ.1 (hInt hXI) intervalIntegrable_const
      (fun s hs=>hX s (hSub hs))
    rw [intervalIntegral.integral_const] at hh
    simp only [sub_zero,smul_eq_mul] at hh
    calc
      _ ≤ σ*(HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^(Scales.beta q+1)*
          Scales.R L n^(5*Scales.alpha q)):=hh
      _ ≤ (T/τ)*(HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^(Scales.beta q+1)*
          Scales.R L n^(5*Scales.alpha q)):=mul_le_mul_of_nonneg_right hσ.2 hXB0
      _ ≤ (1/τ)*(HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^(Scales.beta q+1)*
          Scales.R L n^(5*Scales.alpha q)):=mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hT1 hτ.le) hXB0
      _ = Xbudget:=by
        dsimp only [Xbudget,τ]
        rw [show (1/Scales.tau q L n)*(HierarchySourceMidpointScaleC1.offsetConstant Cvar*
          Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))=
          HierarchySourceMidpointScaleC1.offsetConstant Cvar*
            ((Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))/Scales.tau q L n) by ring,
          offset_clock_eq]
        ring
  have hEp : (∫ s in 0..σ,error s)≤Ebudget*σ:=by
    have hh:=intervalIntegral.integral_mono_on hσ.1 (hInt hEI) intervalIntegrable_const
      (fun s hs=>hEB s (hSub hs))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  have hEp' : (∫ s in 0..σ,error s)≤Ebudget/τ:=by
    calc
      _ ≤ Ebudget*σ:=hEp
      _ ≤ Ebudget*(T/τ):=mul_le_mul_of_nonneg_left hσ.2 hE0
      _ ≤ Ebudget*(1/τ):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT1 hτ.le) hE0
      _ = _:=by ring
  refine ⟨hXp,hEp,hEp',?_⟩
  have hShape : (∫ s in 0..σ,|U0 (time 0 τ s)|+|V0 (time 0 τ s)|+‖ξ (time 0 τ s)‖)=
      (∫ s in 0..σ,|U0 (time 0 τ s)|)+(∫ s in 0..σ,|V0 (time 0 τ s)|)+
        (∫ s in 0..σ,‖ξ (time 0 τ s)‖):=by
    rw [intervalIntegral.integral_add ((hInt hUI).add (hInt hVI)) (hInt hXI),
      intervalIntegral.integral_add (hInt hUI) (hInt hVI)]
  have hRemote : 256*τ*Scales.h L^Scales.beta q*σ≤256*Scales.h L^Scales.beta q*T:=by
    have hCoeff : 0≤256*τ*Scales.h L^Scales.beta q:=
      mul_nonneg (mul_nonneg (by norm_num) hτ.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    have hClock : τ*S=T:=by dsimp only [S];exact mul_div_cancel₀ T hτ.ne'
    calc
      _ ≤ 256*τ*Scales.h L^Scales.beta q*S:=mul_le_mul_of_nonneg_left hσ.2 hCoeff
      _ = 256*Scales.h L^Scales.beta q*(τ*S):=by ring
      _ = _:=by rw [hClock]
  have hCS : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
    le_trans (by norm_num) HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hp:=hP.2.2.2 σ hσ
  rw [hShape] at hp
  exact hp.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hXp) hCS) hRemote) hEp')

end EulerLean.Patch.HierarchySourceDefectErrorBudgetC1
