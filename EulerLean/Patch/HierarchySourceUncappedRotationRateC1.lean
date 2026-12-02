import EulerLean.Patch.HierarchySourceActionRateC1
import EulerLean.Patch.HierarchyNormalizedSourceHessianSharpAt
import EulerLean.Patch.SourceProbabilityMoments

/-!
Actual uncapped normalized rotation derivative.
Source PDF pp.28--29,34--35,75--77: the original physical rotation is
-1/(tau*A). On the SAME original affine clock its normalized value is
-1/A. Actual canonical transport supplies the action jet and BOTH weighted
moment rows before reciprocal differentiation or any variance identity.
The point estimate retains the literal current four-variance sum. No
variance cap, rotation budget, endpoint jet, new threshold or chooser is
assumed or concluded.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUncappedRotationRateC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

theorem rotation_rate {T q L δ S : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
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
    let y := fun z j => centers ν j z
    let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
    let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r : ℝ, 0 < r → r ≤ 1/16 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → (1/2 : ℝ) ≤ ‖centers ν i s-centers ν j s‖) →
      ‖(CenteredChart.axesCLM (y s)).1.1‖ ≤ 3/2 →
      ‖(CenteredChart.axesCLM (y s)).1.2‖ ≤ 3/2 →
      ‖(CenteredChart.axesCLM (y s)).2‖ ≤ 1/16 →
      3/4 ≤ ‖(CenteredChart.axesCLM (y s)).1.1-(CenteredChart.axesCLM (y s)).1.2‖ →
      3/4 ≤ ‖(CenteredChart.axesCLM (y s)).1.1+(CenteredChart.axesCLM (y s)).1.2‖ →
      (1/2 : ℝ) ≤ A s →
      (∀ i, Integrable (fun x : Plane => μ n i (time tin τ s) x • x) volume ∧
        Integrable (fun x : Plane => ν i s x • x) volume ∧
        centers ν i s=d⁻¹ • centers (μ n) i (time tin τ s) ∧
        Integrable (fun x : Plane => μ n i (time tin τ s) x*‖x-centers (μ n) i (time tin τ s)‖^2) volume ∧
        Integrable (fun x : Plane => ν i s x*‖x-centers ν i s‖^2) volume ∧
        CorrectedEnergyStatic.variance (ν i s)=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ n i (time tin τ s)) ∧
        0≤CorrectedEnergyStatic.variance (μ n i (time tin τ s)) ∧
        0≤CorrectedEnergyStatic.variance (ν i s)) ∧
      (∑ i, CorrectedEnergyStatic.variance (ν i s))=
        (Scales.eta q L n)^2*((∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ s)))/(Scales.a q L n)^2) ∧
      O s=-(A s)⁻¹ ∧
      HasDerivAt O
        (PerturbedActionRate.rate (y s) (fun j => centroidRate (ν j) un s)/(A s)^2) s ∧
      |deriv O s| ≤ 384*‖(CenteredChart.axesCLM (y s)).2‖^2+
        2304*τ*Scales.h L^Scales.beta q+
        24*(8192+256*(Scales.positionRatio q L n)^3)*
          (∑ i, CorrectedEnergyStatic.variance (ν i s)) := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  let A := fun z => Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2
  let O := fun z => τ*SourceActionRotationC0.rotation τ d (μ n) (time tin τ z)
  have hd : 0<d := Scales.d_pos q L n
  have hτ : 0<τ := Scales.tau_pos q L n
  have hAll := HierarchySourceActionRateC1.action_rate hT hq hL hScale hδ hδmax hnN hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  intro s hs Z hcarrier hCenters r hr hrmax hMargin hsupp hsep hz hw hξ hm hp hLower
  obtain ⟨hClosed,_,_,hAJet,hABound⟩ :=
    hAll s hs Z hcarrier hCenters r (1/2) hr (by norm_num) (by linarith only [hrmax])
      hMargin hsupp hsep hz hw hξ hm hp
  have ht : time tin τ s∈Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1.le),
      by linarith only [mul_le_mul_of_nonneg_left hs.2.le hτ.le,hEnd]⟩
  have hMoment (i : Fin 4) :
      Integrable (fun x : Plane => μ n i (time tin τ s) x • x) volume ∧
        Integrable (fun x : Plane => ν i s x • x) volume ∧
        centers ν i s=d⁻¹ • centers (μ n) i (time tin τ s) ∧
        Integrable (fun x : Plane => μ n i (time tin τ s) x*‖x-centers (μ n) i (time tin τ s)‖^2) volume ∧
        Integrable (fun x : Plane => ν i s x*‖x-centers ν i s‖^2) volume ∧
        CorrectedEnergyStatic.variance (ν i s)=(d⁻¹)^2*CorrectedEnergyStatic.variance (μ n i (time tin τ s)) ∧
        0≤CorrectedEnergyStatic.variance (μ n i (time tin τ s)) ∧
        0≤CorrectedEnergyStatic.variance (ν i s) := by
    have hTopNow := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow
      (htr n hnN i) (hTop n hnN i) _ ht).1
    have hPosNow := (ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
      (htr n hnN i _ ht) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hpos n hnN i)).2.1
    exact SourceProbabilityMoments.centered_moment hd hTopNow (hcarrier n hnN i) hPosNow 2
  have hVarSum : (∑ i, CorrectedEnergyStatic.variance (ν i s))=
      (Scales.eta q L n)^2*((∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ s)))/(Scales.a q L n)^2) := by
    simp_rw [(hMoment _).2.2.2.2.2.1]
    rw [←Finset.mul_sum]
    change (d⁻¹)^2*(∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ s)))=
      (Scales.eta q L n)^2*((∑ i, CorrectedEnergyStatic.variance (μ n i (time tin τ s)))/(d*Scales.eta q L n)^2)
    field_simp [hd.ne',(Scales.eta_pos q L n).ne']
  have hI : 0≤∑ i, CorrectedEnergyStatic.variance (ν i s) :=
    Finset.sum_nonneg (fun i _ => (hMoment i).2.2.2.2.2.2.2)
  have hε (i : Fin 4) : |strength i|=1 := by fin_cases i <;> norm_num [strength]
  have hHessian := HierarchyNormalizedSourceHessianSharpAt.bound_at hq hL hδ hδmax hr hnN
    hMargin strength hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht Z hcarrier hCenters
  have hHSharp : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s≤
      256*(Scales.positionRatio q L n)^3 := hHessian.2.2.2.2
  have hApos : 0<A s := lt_of_lt_of_le (by norm_num) hLower
  let aRate := PerturbedActionRate.rate (y s) (fun j => centroidRate (ν j) un s)
  have hEq : O =ᶠ[𝓝 s] (fun z => -(A z)⁻¹) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    change τ*(-(τ*SourceActionRotationC0.action d (μ n) (time tin τ z))⁻¹)=-(A z)⁻¹
    rw [←hClosed z hz,mul_inv,mul_neg,←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
  have hAJet' : HasDerivAt A aRate s := by exact hAJet
  have hNegInv : HasDerivAt (fun z => -(A z)⁻¹) (aRate/(A s)^2) s := by
    simpa only [Pi.neg_apply,Pi.inv_apply,neg_div,neg_neg] using! (hAJet'.inv hApos.ne').neg
  have hOJet : HasDerivAt O (aRate/(A s)^2) s :=
    hNegInv.congr_of_eventuallyEq hEq
  have hFour : 1≤4*(A s)^2 := by nlinarith only [hLower]
  have hAbs : |deriv O s|≤4*|deriv A s| := by
    rw [hOJet.deriv,abs_div,abs_of_pos (sq_pos_of_pos hApos)]
    apply (div_le_iff₀ (sq_pos_of_pos hApos)).2
    rw [hAJet'.deriv]
    nlinarith only [mul_le_mul_of_nonneg_right hFour (abs_nonneg aRate)]
  refine ⟨hMoment,hVarSum,hEq.eq_of_nhds,hOJet,?_⟩
  have hRate : |deriv A s|≤96*‖(CenteredChart.axesCLM (y s)).2‖^2+
      576*τ*Scales.h L^Scales.beta q+
      6*(8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ i, CorrectedEnergyStatic.variance (ν i s)) := by
    norm_num only [show (1024 : ℝ)/(1/2)^3=8192 by norm_num] at hABound
    exact hABound
  nlinarith only [hAbs,hRate,mul_le_mul_of_nonneg_right hHSharp hI]

end EulerLean.Patch.HierarchySourceUncappedRotationRateC1
