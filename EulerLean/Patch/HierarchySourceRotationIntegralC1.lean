import EulerLean.Patch.HierarchySourceActionIntegralC1

/-!
# Actual numerical normalized rotation variation on every original prefix

Source PDF pp.34--35,(4.7)--(4.9). SAME original flow, source disks and
honest whole stopped geometry/concentration first produce the actual
numerical physical action variation. Genuine closed first moments and
source-chart reconstruction derive the literal physical action lower
guard before canonical reciprocal/rotation calculus is used.

Actual normalized rotation O(s)=tau*physicalOmega(tau*s) is genuinely AC
and its absolute derivative is L1 BEFORE the numerical prefix bound.
The bound is four times the ACTUAL physical action budget at tau*sigma;
the full positive physical time factor tau*sigma is retained. No rotation
jet/AC/I or desired variation is supplied. The source negative sign and
original tau=d²/Gamma are unchanged. No endpoint time jet, phase choice,
large-normalized-duration shortcut or numerical W allowance is inferred.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceRotationIntegralC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Genuine AC and derivative L1 precede the numerical rotation-prefix estimate. -/
theorem prefix_variation {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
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
    (C : Plane) (U0 V0 θ0 : ℝ)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 U0 V0 θ0 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    (∀ s ∈ Icc (0 : ℝ) S, ∃ A U V θ : ℝ, ∃ ξ : Plane,
      |A-1| ≤ 1/16 ∧ |U| ≤ 1/16 ∧ |V| ≤ 1/16 ∧ ‖ξ‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun j => centers ν j s)=FullChartSmooth.inverseTuple ((A,U,V),(θ,ξ))) →
    let O := fun s => τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ s)
    ∀ σ ∈ Icc (0 : ℝ) S,
      AbsolutelyContinuousOnInterval O 0 σ ∧
      Integrable (fun s => |deriv O s|) ((volume : Measure ℝ).restrict (Icc 0 σ)) ∧
      (∫ s in 0..σ, |deriv O s|) ≤
        4*HierarchySourceActionIntegralC1.actionConstant Cvar*
          (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*σ) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let S := T/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  intro hSupp hChart
  have hData := HierarchySourceActionIntegralC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hZ
    hcarrier hCenters hRadius hVariance C U0 V0 θ0 hDisk hSupp hChart
  have hChartP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (1/2 : ℝ) ≤ SourceActionRotationC0.action d (μ n) t := by
    let s := t/τ
    have hs : s ∈ Icc (0 : ℝ) S :=
      ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).mpr ht.2⟩
    have hTime : time 0 τ s=t := by dsimp only [time,s];field_simp;ring
    have hTimeC : time 0 τ s ∈ Icc (0 : ℝ) T := by rw [hTime];exact ht
    have hMom := SourceNormalizedMidpointC1.at_time hd hflow (fun j => htr n hnN j)
      (hTop n hnN) hTimeC (fun _ => Z t+(Scales.R L n : Plane)) (fun _ => δ*Scales.R L n)
      (by simpa only [hTime] using hcarrier t ht n hnN)
    have hhalf (a b : Plane) : (d⁻¹ • a-d⁻¹ • b)/(2 : Plane)=(2*d)⁻¹ • (a-b) := by
      simp only [Complex.real_smul,div_eq_mul_inv]
      push_cast
      simp only [mul_inv_rev]
      ring
    have hEq : Intrinsic.A (CenteredChart.axesCLM (fun j => centers ν j s)).1.1
        (CenteredChart.axesCLM (fun j => centers ν j s)).1.2=SourceActionRotationC0.action d (μ n) t := by
      change Intrinsic.A ((centers ν 0 s-centers ν 1 s)/(2 : Plane))
        ((centers ν 2 s-centers ν 3 s)/(2 : Plane))=_
      have hC (j : Fin 4) : centers ν j s=d⁻¹ • centers (μ n) j t := by
        simpa only [hTime] using (hMom.1 j).2.2
      simp_rw [hC]
      exact congrArg₂ Intrinsic.A (hhalf _ _) (hhalf _ _)
    obtain ⟨A,U,V,θ,ξ,hA,hU,hV,_,hchart⟩ := hChart s hs
    have hApos : 0 < A := by linarith [(abs_le.mp hA).1]
    rw [←hEq,show (CenteredChart.axesCLM (fun j => centers ν j s)).1=Reconstruction.fromSaddle A U V θ from
      congrArg Prod.fst hchart]
    rw [(Reconstruction.fromSaddle_coordinates A U V θ hApos hU hV).1]
    linarith [(abs_le.mp hA).1]
  have hRotation := CanonicalSourceActionRotationC0.rotation_data hT hτ hd hflow hΩtr hΩ1 hΩTop
    (fun j => htr n hnN j) (h1 n hnN) (hc n hnN) (hμ n hnN) hChartP
  intro σ hσ
  have ht : τ*σ ∈ Icc (0 : ℝ) T :=
    ⟨mul_nonneg hτ.le hσ.1,(mul_le_mul_of_nonneg_left hσ.2 hτ.le).trans_eq
      (by change Scales.tau q L n*(T/Scales.tau q L n)=T;field_simp [(Scales.tau_pos q L n).ne'])⟩
  have hh := hRotation.2.2.2.2.2.2 0 σ (by norm_num) hσ.1 (by simpa only [zero_add] using ht.2)
  refine ⟨hh.2.1,hh.2.2.1,?_⟩
  have hA := (hData.2.2.2.2 (τ*σ) ht).1
  have hLe := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 4)
  exact hh.2.2.2.trans (by simpa only [zero_add,mul_assoc] using hLe)

end EulerLean.Patch.HierarchySourceRotationIntegralC1
