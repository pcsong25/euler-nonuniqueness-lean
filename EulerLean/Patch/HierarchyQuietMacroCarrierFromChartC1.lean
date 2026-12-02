import EulerLean.Patch.HierarchyQuietMacroCarrierC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.SourceChartPhysicalRadiusC1
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Quiet macro improvement from the actual carrier and normalized chart

Source PDF pp.12,34. The SAME original canonical RLF/tag transport gives
current L1/Top, nonnegativity and actual unit mass. Honest all-tag macro
carriers then put the actual physical centroids in those SAME balls,
with first-moment integrability established BEFORE their localization.

At each closed physical t, the literal normalized query t/tau belongs to
[0,T/tau]. BOTH genuine first integrals and actual centroid scaling
precede the SAME normalized chart's radius-two geometry and physical2d
arithmetic-mean bound. The old actual quiet macro theorem is invoked
ONCE with those derived data, preserving its exact conclusion and clock.
No center/radius/mean/carrier-improvement certificate, new stop, phase
regularity, quiet selection or nonexit is assumed or claimed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietMacroCarrierFromChartC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem bound {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (hCost:(136+8*HierarchySourceMidpointScaleC1.offsetConstant Cvar)*
      Scales.h L^Scales.beta q*Scales.R L n+
      33792*Cvar*(Scales.d q L n/Scales.tau q L n)*(Scales.eta q L n)^2≤δ*Scales.R L n/4)
    (hSize:(2+r)*Scales.d q L n≤δ*Scales.R L n/2)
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
    :
    let Z:=TransportedCanonicalReference.reference T Ω
    ∀ (_hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (A0 U0 V0 θ0 : ℝ)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      ((Scales.R L n:Plane)+Scales.d q L n • CenteredGeometry.configuration A0 U0 V0 θ0 0 i)),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    ∀t∈Icc (0:ℝ) T,
      ‖SourceMeanCenter.center (μ n) t-Z t-(Scales.R L n:Plane)‖≤δ*Scales.R L n/4 ∧
      ∀j:Fin 4,
        (Integrable (fun x:Plane=>μ n j t x • x) volume ∧
          Integrable (fun y:Plane=>ν j (t/τ) y • y) volume ∧
          centers ν j (t/τ)=d⁻¹ • centers (μ n) j t) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ n) j t) (d*r)→μ n j t x=0) ∧
        (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L n:Plane))
          (3*δ*Scales.R L n/4)→μ n j t x=0) ∧
        SourceEssentialSupport.essentialSupport (μ n j t)⊆
          Metric.ball (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n) := by
  dsimp only
  let Z:=TransportedCanonicalReference.reference T Ω
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  intro hcarrier hVariance A0 U0 V0 θ0 hDisk hSupp hChart
  have hTopCurrent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):MemLp (μ n j t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN j t ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr hp.1) (hTopCurrent t ht j) hp.2.1
      (hp.2.2.trans (hmass n hnN j))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier t ht n hnN j)).2.2
  have hRadius (t:ℝ) (ht:t∈Icc (0:ℝ) T):∀j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖≤2*d:=by
    let s:=t/τ
    have hs:s∈Icc (0:ℝ) S:=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime:time 0 τ s=t:=by dsimp only [time,s];field_simp;ring
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,hξ,hchart⟩:=hChart s hs
    have hChartCurrent:CenteredChart.axesCLM
        (fun j=>center (CanonicalSpatialRescaling.density d 1 (μ n j t)))=
          FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)):=by
      change CenteredChart.axesCLM
        (fun j=>center (CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ s))))=
          FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ)) at hchart
      simpa only [hTime] using hchart
    exact (SourceChartPhysicalRadiusC1.bound_at hd (fun j=>μ n j t) (hTopCurrent t ht)
      (fun _=>Z t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n)
      (fun j=>hcarrier t ht n hnN j) hA hU hV hξ hChartCurrent).2
  exact HierarchyQuietMacroCarrierC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax hnN hMargin
    hCost hSize hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    hcarrier hCenters hRadius hVariance A0 U0 V0 θ0 hDisk hSupp hChart

end EulerLean.Patch.HierarchyQuietMacroCarrierFromChartC1
