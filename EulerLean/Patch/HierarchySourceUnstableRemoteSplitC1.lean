import EulerLean.Patch.HierarchySourceUnstableResidualC1
import EulerLean.Patch.HierarchyNormalizedRemoteSplit

/-!
# Exact actual unstable equation with both centered remote fields

Source printed53--54, the exact equation before (5.20). Original canonical
transport and literal signed partition give the lower/upper normalization.
The genuine current first moments and interior centroid jets are retained
from the original residual producer before the two projected terms are
separated. Each partial field subtracts its value at the same frozen query
mean, after unshifted x=d*y normalization. No moving-frame velocity or
mean time derivative is subtracted. The whole index n stays removed and
both endpoint sums include their original four signed tags.

This retains the ENTIRE parent output and adds exact identities only.
No proportional estimate, field certificate, phase path, weighted source
law, crossing or activation is a premise or conclusion.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUnstableRemoteSplitC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField FullChartSmooth HierarchySourceUnstableResidualC1
open scoped ENNReal Topology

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
      let Hl:=HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.lower q L n strength μ) s m
      let Hu:=HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m
      ((∀ j,Integrable (fun x:Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
      (∀ j,Integrable (fun x:Plane=>ν j s x • un s x) volume) ∧
      HasDerivAt y (fun j=>centroidRate (ν j) un s) s ∧
      HasDerivAt Ua (coordinateRate p.1*p.1.2.1+offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p H+patch θ₀ p e) s ∧
      deriv Ua s-coordinateRate p.1*p.1.2.1=offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p H+patch θ₀ p e ∧
      |offset θ₀ p|≤C*‖p.2.2‖^2 ∧ |patch θ₀ p e|≤C*E) ∧
      (∀x:Plane,H x-H 0=Hl x+Hu x) ∧
      HasDerivAt Ua (coordinateRate p.1*p.1.2.1+offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p Hl+
        SourceProjectedExteriorDifference.projected θ₀ p Hu+patch θ₀ p e) s ∧
      deriv Ua s-coordinateRate p.1*p.1.2.1=offset θ₀ p+
        SourceProjectedExteriorDifference.projected θ₀ p Hl+
        SourceProjectedExteriorDifference.projected θ₀ p Hu+patch θ₀ p e := by
  obtain ⟨C,hC,hBound⟩:=HierarchySourceUnstableResidualC1.exists_bound
  refine ⟨C,hC,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z j=>centers ν j z
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep θ₀ p hp hθ hξ hchart
  have hOld:=hBound hT hq hL hScale hδ hδmax hnN hS htin hEnd hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hc hμ s hs Z hcarrier hCenters r ell hr hell hrl hMargin
    hsupp hsep θ₀ p hp hθ hξ hchart
  have hτ:0<τ:=Scales.tau_pos q L n
  have ht:time tin τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1.le),
      by linarith only [mul_le_mul_of_nonneg_left hs.2.le hτ.le,hEnd]⟩
  let m:=Vortex.centroid (y s 0) (y s 1) (y s 2) (y s 3)
  have hSplit:=HierarchyNormalizedRemoteSplit.normalized_exterior_split q L hnN strength
    hflow hΩtr μ μ₀ htr hInit h1 hTop tin s ht
  have hProjection:=hSplit.2.2.2 m θ₀ p
  dsimp only [m,y,ν,Vn,un,d,τ] at hProjection
  refine ⟨hOld,?_,?_,?_⟩
  · simpa only [add_zero] using hSplit.2.2.1 m
  · simpa only [hProjection,add_assoc] using hOld.2.2.2.1
  · simpa only [hProjection,add_assoc] using hOld.2.2.2.2.1

end EulerLean.Patch.HierarchySourceUnstableRemoteSplitC1
