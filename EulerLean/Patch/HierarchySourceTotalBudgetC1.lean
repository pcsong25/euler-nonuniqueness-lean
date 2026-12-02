import EulerLean.Patch.HierarchySourceDefectTerminalBudgetC1
import EulerLean.Patch.HierarchySourceLiteralNormCostC1
import EulerLean.Patch.HierarchySourceRotationIntegralC1
import EulerLean.Patch.HierarchySourceInstantaneousBudgetC1

/-!
# Actual complete literal source budget, with the terminal U retained

Frozen source PDF pp.23--24,33--35,(3.12),(4.7)--(4.9). SAME original
canonical-total/tag transports, source initial disks and honest current
stopped geometry produce actual normalized rotation AC, genuine L1 of
ALL SIX literal source cost terms and the bounded instantaneous image.
No incoming AC, norm/derivative/defect integrability, supremum, action or
numerical budget certificate is supplied.

Actual source-chart geometry derives observed component separation.
The FULL frozen-i/receiving-j remote material norm, original negative
rotation, actual mean DERIVATIVE, nonzero offset and physical duration
are preserved. Genuine component integrability precedes splitting each
prefix integral; actual boundedness/nonemptiness precede the real supremum.
Every normalized prefix has the quantitative TOTAL bound, retaining the
ACTUAL terminal U and original offset/error budgets. This does not yet
select the paper's C0, improve stopped geometry/concentration, prove a
weighted DeltaU mechanism, construct finite histories or prove the main
pair. Whole-original-slab chart inputs remain honest; later-stage use
requires a genuine restriction/restart.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceTotalBudgetC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem bound {T q L δ Cvar r c : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16) (hcsep : 0 < c) (hcsepmax : c ≤ 1/2)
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
    (Z : ℝ → Plane) (hZAC : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖)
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
    AbsolutelyContinuousOnInterval O 0 S ∧
      Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ ∈ Icc (0 : ℝ) S,
        BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0 : ℝ) σ) ∧
        SourceRotationBudget.total σ r strength ν Vn O ≤
          (2+64*(Scales.h L)^2)+(65856+131072/c)*Scales.h L^Scales.beta q+
          4*HierarchySourceActionIntegralC1.actionConstant Cvar*
            (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ)+
          (HierarchySourceDefectBoundC1.shapeConstant*
            ((2/3:ℝ)*(|U σ|-|Uinit|+HierarchySourceStableBoundC1.stableConstant Cvar*
                (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ))+
              HierarchySourceStableBoundC1.stableConstant Cvar*
                (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ)+Xbudget)+
            256*Scales.h L^Scales.beta q*T+Ebudget/τ) := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let O:=fun s=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0≤S:=div_nonneg hT.le hτ.le
  have hEnd : (0:ℝ)+τ*S=T:=by dsimp only [S];field_simp;ring
  have hZ : ContinuousOn Z (Icc (0:ℝ) T):=hZAC.continuousOn.mono Icc_subset_uIcc
  have hε (j:Fin 4) : |strength j|=1:=by fin_cases j <;> norm_num [strength]
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hChartEx (s:ℝ) (hs:s∈Icc (0:ℝ) S) : ∃ AA UU VV Θ : ℝ, ∃ Ξ : Plane,
      |AA-1|≤1/16 ∧ |UU|≤1/16 ∧ |VV|≤1/16 ∧ ‖Ξ‖≤1/16 ∧
      CenteredChart.axesCLM (fun j=>centers ν j s)=FullChartSmooth.inverseTuple ((AA,UU,VV),(Θ,Ξ)):=
    ⟨A s,U s,V s,θ s,ξ s,hA s hs,hU s hs,hV s hs,hξ s hs,hchart s hs⟩
  have hInstant:=HierarchySourceInstantaneousBudgetC1.bound hT.le hq hL hScale hδ.le hδmax hr
    hnN hMargin strength hε hZ hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass hcarrier hCenters
    0 S (by norm_num) hS hEnd.le (fun s hs=>
      ⟨A s,U s,V s,θ s,ξ s,hA s hs,hU s hs,hV s hs,hchart s hs⟩)
  have hRotation:=HierarchySourceRotationIntegralC1.prefix_variation hT hT1 hq hL hScale hδ hδmax
    hCvar hr hrmax hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit 0 θinit hDisk hSupp hChartEx
  have hW:=HierarchySourceDefectTerminalBudgetC1.prefix_bound hT hT1 hq hL hScale hδ hδmax
    hCvar hr hrmax hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk hSupp A U V θ ξ hA hU hV hξ hchart
  have hPoint (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 4) (hji:j≠i) :
      c*d≤‖centers (μ n) i t-centers (μ n) j t‖:=by
    let s:=t/τ
    have hs : s∈Icc (0:ℝ) S:=⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime : time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    have hMom:=SourceNormalizedMidpointC1.at_time hd hflow (htr n hnN) (hTop n hnN)
      (by rw [hTime];exact ht) (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (by simpa only [hTime] using hcarrier t ht n hnN)
    have hC (k:Fin 4) : centers ν k s=d⁻¹ • centers (μ n) k t:=by
      simpa only [hTime] using (hMom.1 k).2.2
    have hrec:=OffsetErrors.configuration_reconstruction (fun k=>centers ν k s)
    have hi:=congrFun hrec i
    have hj:=congrFun hrec j
    rw [hchart s hs] at hi hj
    have hDiff : centers ν i s-centers ν j s=
        CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) i-
          CenteredGeometry.configuration (A s) (U s) (V s) (θ s) (ξ s) j:=by
      rw [←hi,←hj]
      exact add_sub_add_left_eq_sub _ _ _
    have hSep : (1/2:ℝ)≤‖centers ν i s-centers ν j s‖:=by
      rw [hDiff]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hA s hs) (hU s hs) (hV s hs) (hξ s hs)).2.2 i j hji.symm
    rw [hC,hC,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le] at hSep
    have hSepDiv : (1/2:ℝ)≤‖centers (μ n) i t-centers (μ n) j t‖/d:=by
      simpa only [div_eq_mul_inv,mul_comm] using hSep
    exact (mul_le_mul_of_nonneg_right hcsepmax hd.le).trans ((le_div_iff₀ hd).mp hSepDiv)
  have hNorm:=HierarchySourceLiteralNormCostC1.cost_bound hT hT1 hq hL hScale hδ.le hδmax
    hcsep (by linarith : c≤1) hr hnN hMargin strength hε hZAC hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hc hμ hcarrier hCenters hPoint hSame
  have hNAll:=hNorm 0 S (by norm_num) hS hEnd.le
  have hRAll:=hRotation S ⟨hS,le_rfl⟩
  have hNI : Integrable (SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hNAll.1
  have hBudgetI : Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=by
    change Integrable (fun s=>SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn s+
      |deriv O s|+(PrescribedExteriorTransport.sourceDefect strength ν Vn
        (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)) _
    simpa only [Pi.add_apply] using! (hNI.add hRAll.2.1).add hW.1
  refine ⟨hRAll.1,hBudgetI,?_⟩
  intro σ hσ
  have hSubset : Icc (0:ℝ) σ⊆Icc (0:ℝ) S:=Icc_subset_Icc le_rfl hσ.2
  have hBound : BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ):=
    hInstant.2.1.mono (image_mono hSubset)
  have hSup : sSup (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ)≤2+64*(Scales.h L)^2:=by
    apply csSup_le (show (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ).Nonempty from
      ⟨_,0,⟨le_rfl,hσ.1⟩,rfl⟩)
    rintro _ ⟨s,hs,rfl⟩
    exact (hInstant.1 s (hSubset hs)).2.2.2
  have hEndP : (0:ℝ)+τ*σ≤T:=by
    have hh:=mul_le_mul_of_nonneg_left hσ.2 hτ.le
    linarith only [hh,hEnd]
  have hNP:=hNorm 0 σ (by norm_num) hσ.1 hEndP
  have hRP:=hRotation σ hσ
  have hWIP : IntervalIntegrable (fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ)) volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (hW.1.mono_measure (Measure.restrict_mono hSubset le_rfl))
  have hDIP : IntervalIntegrable (fun s=>|deriv O s|) volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr hRP.2.1
  refine ⟨hBound,?_⟩
  change sSup (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) σ)+
    (∫ s in 0..σ,SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn s+|deriv O s|+
      (PrescribedExteriorTransport.sourceDefect strength ν Vn
        (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O s:ℝ))≤_
  rw [intervalIntegral.integral_add (hNP.1.add hDIP) hWIP,
    intervalIntegral.integral_add hNP.1 hDIP]
  linarith only [hSup,hNP.2,hRP.2.2,hW.2 σ hσ]

end EulerLean.Patch.HierarchySourceTotalBudgetC1
