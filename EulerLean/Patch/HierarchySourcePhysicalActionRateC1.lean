import EulerLean.Patch.HierarchySourceActionRateC1

/-!
Physical-time action jet derived from the actual hierarchy centroid jet.
The source clock is unshifted in space and has positive rate tau = d²/Gamma.
The closed-prefix action identity is used only on a neighborhood of an interior
query, so no endpoint derivative or new flow regularity is asserted.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourcePhysicalActionRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- Inverse affine-clock conversion of the actual source action rate. All flow,
geometry and chart inputs are those of the normalized producer; the physical
jet and bound are conclusions. No numerical time-integrated budget is claimed. -/
theorem physical_action_rate {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (hS : 0 ≤ S) {tin : ℝ} (htin : 0 ≤ tin)
    (hEnd : tin+Scales.tau q L n*S ≤ T)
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
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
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
      ‖(CenteredChart.axesCLM (y s)).1.1‖ ≤ 3/2 →
      ‖(CenteredChart.axesCLM (y s)).1.2‖ ≤ 3/2 →
      ‖(CenteredChart.axesCLM (y s)).2‖ ≤ 1/16 →
      3/4 ≤ ‖(CenteredChart.axesCLM (y s)).1.1-(CenteredChart.axesCLM (y s)).1.2‖ →
      3/4 ≤ ‖(CenteredChart.axesCLM (y s)).1.1+(CenteredChart.axesCLM (y s)).1.2‖ →
      HasDerivAt (SourceActionRotationC0.action d (μ n))
        (PerturbedActionRate.rate (y s) (fun j => centroidRate (ν j) un s)/τ) (time tin τ s) ∧
      |deriv (SourceActionRotationC0.action d (μ n)) (time tin τ s)| ≤
        (96/τ)*‖(CenteredChart.axesCLM (y s)).2‖^2+576*Scales.h L^Scales.beta q+
          (6/τ)*(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
            (∑ j, CorrectedEnergyStatic.variance (ν j s)) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hAll := HierarchySourceActionRateC1.action_rate hT hq hL hScale hδ hδmax hnN hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep hz hw hξ hm hp
  obtain ⟨hClosed,_,_,hJet,hBound⟩ :=
    hAll s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep hz hw hξ hm hp
  let t := time tin τ s
  let g := fun z : ℝ => (z-tin)/τ
  let aRate := PerturbedActionRate.rate (y s) (fun j => centroidRate (ν j) un s)
  let b := 96*‖(CenteredChart.axesCLM (y s)).2‖^2+576*τ*Scales.h L^Scales.beta q+
    6*(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
      (∑ j, CorrectedEnergyStatic.variance (ν j s))
  have hClock (z : ℝ) : time tin τ (g z)=z := by dsimp only [g,time];field_simp [hτ.ne'];ring
  have hgt : g t=s := by dsimp only [g,t,time];field_simp [hτ.ne'];ring
  have hG : HasDerivAt g τ⁻¹ t := by
    simpa only [g, id_eq, one_div] using ((hasDerivAt_id t).sub_const tin).div_const τ
  have hJetG : HasDerivAt A aRate (g t) := by rw [hgt];exact hJet
  have hComp := hJetG.comp t hG
  have hGT : Tendsto g (𝓝 t) (𝓝 s) := by
    have hGC : Continuous g := by dsimp only [g];fun_prop
    simpa only [hgt] using hGC.tendsto t
  have hEq : SourceActionRotationC0.action d (μ n) =ᶠ[𝓝 t] (fun z => A (g z)) := by
    filter_upwards [hGT.eventually (Icc_mem_nhds hs.1 hs.2)] with z hz
    have hh := hClosed (g z) hz
    rw [hClock z] at hh
    exact hh.symm
  have hPhys : HasDerivAt (SourceActionRotationC0.action d (μ n)) (aRate/τ) t := by
    simpa only [div_eq_mul_inv] using hComp.congr_of_eventuallyEq hEq
  have hJet' : HasDerivAt A aRate s := hJet
  have hRateBound : |aRate| ≤ b := by
    rw [←hJet'.deriv]
    exact hBound
  refine ⟨hPhys,?_⟩
  rw [hPhys.deriv,abs_div,abs_of_pos hτ]
  calc
    _ ≤ b/τ := div_le_div_of_nonneg_right hRateBound hτ.le
    _ = _ := by dsimp only [b, τ];field_simp [Scales.tau_pos q L n |>.ne',hell.ne'];ring

end EulerLean.Patch.HierarchySourcePhysicalActionRateC1
