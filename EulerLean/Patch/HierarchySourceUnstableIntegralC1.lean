import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Foundation.UnstableACIntegralBound

/-!
# Actual source unstable-coordinate prefix integral

Source PDF pp.33--34,(4.7)--(4.8). SAME original canonical-total/tag data,
initial source disks and honest WHOLE stopped history first produce the
actual U_AC, actual U(0)=Uinit and shared scalar residual bound. The true
source saddle rate is >=3/2. Genuine unstable AC calculus then yields
EVERY closed normalized prefix integral with actual terminal |U| retained.

No U jet/AC/integrability, initial-coordinate identity, numerical residual,
crossing, future U cap, phase continuity/rechoice or integral budget is
an input. The exact duration cost is C*(h^beta+eta²/tau)*(tau*sigma).
This is an actual-U implication, not the later weighted DeltaU mechanism,
reference/entrance allowance or a completed source(4.9) bootstrap.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUnstableIntegralC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Original stopped source transport gives the honest terminal-preserving U integral. -/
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
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    U 0=Uinit ∧ AbsolutelyContinuousOnInterval U 0 S ∧
      Integrable (fun s=>|U s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      ∀ σ∈Icc (0:ℝ) S, (∫ s in 0..σ,|U s|)≤(2/3:ℝ)*
        (|U σ|-|Uinit|+HierarchySourceStableBoundC1.stableConstant Cvar*
          (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ)) := by
  dsimp only
  let τ:=Scales.tau q L n
  let S:=T/τ
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hS : 0≤S:=div_nonneg hT.le hτ.le
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hData:=HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  obtain ⟨hU0,_hV0,_hAAC,hUAC,_hVAC,_hVI,hRate,_⟩:=hData
  let K:=HierarchySourceStableBoundC1.stableConstant Cvar*
    (τ*Scales.h L^Scales.beta q+(Scales.eta q L n)^2)
  have hR : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      |deriv U s-coordinateRate (A s,U s,V s)*U s|≤K:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hh:=hRate s hs
    dsimp only [K]
    linarith only [hh,abs_nonneg (deriv A s),abs_nonneg (deriv V s+coordinateRate (A s,U s,V s)*V s)]
  have hLw : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      (3/2:ℝ)≤coordinateRate (A s,U s,V s):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact SourceSaddleRateLowerBound.three_halves_le (A s) (U s) (V s)
      (hA s (Ioo_subset_Icc_self hs)) (hU s (Ioo_subset_Icc_self hs)) (hV s (Ioo_subset_Icc_self hs))
  have hI:=UnstableACIntegralBound.constant_bound hS hUAC (by norm_num : (0:ℝ)<3/2) hR hLw
  refine ⟨hU0,hUAC,hI.1,?_⟩
  intro σ hσ
  have hh:=hI.2 σ hσ
  rw [hU0] at hh
  have hClock : K*σ=HierarchySourceStableBoundC1.stableConstant Cvar*
      (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ):=by
    dsimp only [K]
    field_simp [hτ.ne']
  rw [hClock] at hh
  convert hh using 1; ring

end EulerLean.Patch.HierarchySourceUnstableIntegralC1
