import EulerLean.Patch.HierarchySourceDefectErrorBudgetC1
import EulerLean.Patch.HierarchySourceUnstableIntegralC1

/-!
# Actual terminal-preserving source-defect prefix budget

Source PDF pp.33--34,(4.7)--(4.8). SAME original history and normalized
coordinate paths produce actual physical-time coordinate traces through
GENUINE first-moment/centroid scaling. Actual chart reconstruction gives
all pair separations before applying the offset/variance error budget.
The actual stable and unstable source consumers bound the remaining two
integrals on the SAME clock. Every actual terminal U value is retained.
No Pe, coordinate AC/jet, norm, W integrability/cost, phase continuity,
crossing, future U cap or desired numerical allowance is an input.
This is not the later weighted DeltaU/entrance/reference mechanism or a
completed source(4.9) common bootstrap. Later stages require their own
honest original-flow restriction/restart; no pre-entry chart is inserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceDefectTerminalBudgetC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Genuine W L1 and every prefix budget, retaining the actual terminal U. -/
theorem prefix_bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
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
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S, (∫ s in 0..σ,Wn s)≤HierarchySourceDefectBoundC1.shapeConstant*
        ((2/3:ℝ)*(|U σ|-|Uinit|+HierarchySourceStableBoundC1.stableConstant Cvar*
            (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ))+
          HierarchySourceStableBoundC1.stableConstant Cvar*
            (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ)+Xbudget)+
        256*Scales.h L^Scales.beta q*T+Ebudget/τ := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0≤S:=div_nonneg hT.le hτ.le
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  let AP:=fun t=>A (t/τ)
  let UP:=fun t=>U (t/τ)
  let VP:=fun t=>V (t/τ)
  let ΘP:=fun t=>θ (t/τ)
  let ΞP:=fun t=>ξ (t/τ)
  have hInv (t:ℝ) (ht:t∈Icc (0:ℝ) T) : t/τ∈Icc (0:ℝ) S:=
    ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    change 0≤0+τ*s ∧ 0+τ*s≤T
    refine ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),?_⟩
    have hh:=mul_le_mul_of_nonneg_left hs.2 hτ.le
    simpa only [S,mul_div_cancel₀ _ hτ.ne',zero_add] using hh
  have hCancel (s:ℝ) : time 0 (Scales.tau q L n) s/(Scales.tau q L n)=s:=by
    simp only [time,zero_add,mul_div_cancel_left₀ _ (Scales.tau_pos q L n).ne']
  have hCancelInv (t:ℝ) : time 0 τ (t/τ)=t:=by
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hC (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=d⁻¹ • centers (μ n) j (time 0 τ s):=by
    have hh:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN) (hTime s hs)
      (fun _=>Z (time 0 τ s)+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (hcarrier _ (hTime s hs) n hnN)
    exact (hh.1 j).2.2
  have hAP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |AP t-1|≤1/16:=hA _ (hInv t ht)
  have hUP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |UP t|≤1/16:=hU _ (hInv t ht)
  have hVP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : |VP t|≤1/16:=hV _ (hInv t ht)
  have hΞP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : ‖ΞP t‖≤1/16:=hξ _ (hInv t ht)
  have hChartP (t:ℝ) (ht:t∈Icc (0:ℝ) T) : CenteredChart.axesCLM
      (fun j=>d⁻¹ • centers (μ n) j t)=FullChartSmooth.inverseTuple ((AP t,UP t,VP t),(ΘP t,ΞP t)):=by
    have hh:=hchart _ (hInv t ht)
    have heq : (fun j=>centers ν j (t/τ))=(fun j=>d⁻¹ • centers (μ n) j t):=by
      funext j
      rw [hC _ (hInv t ht),hCancelInv]
    rw [heq] at hh
    exact hh
  have hSepP (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 4) (hji:j≠i) :
      (1/2:ℝ)≤‖d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t‖:=by
    have hrec:=OffsetErrors.configuration_reconstruction (fun k=>d⁻¹ • centers (μ n) k t)
    have hi:=congrFun hrec i
    have hj:=congrFun hrec j
    rw [hChartP t ht] at hi hj
    have hDiff : d⁻¹ • centers (μ n) i t-d⁻¹ • centers (μ n) j t=
        CenteredGeometry.configuration (AP t) (UP t) (VP t) (ΘP t) (ΞP t) i-
          CenteredGeometry.configuration (AP t) (UP t) (VP t) (ΘP t) (ΞP t) j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    rw [hDiff]
    exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hAP t ht) (hUP t ht) (hVP t ht) (hΞP t ht)).2.2 i j hji.symm
  have hBudget:=HierarchySourceDefectErrorBudgetC1.prefix_bounds hT hT1 hq hL hScale hδ hδmax hr hrmax
    hCvar hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ hZ
    hcarrier hCenters AP UP VP ΘP ΞP hAP hUP hVP hΞP hChartP hSepP hRadius hVariance
    C Uinit 0 θinit hDisk hSupp
  simp only [UP,VP,ΞP,τ,hCancel] at hBudget
  obtain ⟨hWI,_,_,_,_,hPref⟩:=hBudget
  have hStable:=HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  obtain ⟨_,_,_,_,_,_,_,_,_,hVCost⟩:=hStable
  have hUnstable:=HierarchySourceUnstableIntegralC1.prefix_bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  have hC0 : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
    le_trans (by norm_num) HierarchySourceDefectBoundC1.one_le_shapeConstant
  refine ⟨hWI,?_⟩
  intro σ hσ
  have hp:=(hPref σ hσ).2.2.2
  have hUV:=add_le_add (hUnstable.2.2.2 σ hσ) (hVCost σ hσ)
  exact hp.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hUV le_rfl) hC0) le_rfl) le_rfl)

end EulerLean.Patch.HierarchySourceDefectTerminalBudgetC1
