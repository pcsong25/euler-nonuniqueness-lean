import EulerLean.Patch.TransportedHierarchyCentroidSpeed

/-!
# Actual centroid correction with a local core and uniform analytic constant

Source PDF pp.28--32. An observed configuration has its own separation/core
parameter sigma. Its actual core is NOT shrunk to a smaller common cGap.
The existing genuine centroid averaging/variance producer is called at sigma;
only AFTER that actual estimate is proved is its numerical coefficient
bounded by the one fixed cGap<=sigma. This permits mixed source stages with
local core sizes and one uniform analytic allowance, without a false carrier
inclusion. No stage geometry, moment, derivative or desired norm is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.VariableCoreCentroidSpeed
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem bound {T q L δ cGap σ : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap) (hGap : cGap ≤ σ) (hc1 : σ ≤ 1)
    (hMargin : Scales.h L/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ∈ Finset.univ.erase i,
      σ*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ k j) t) (σ*Scales.d q L k/32) → μ k j t y=0) :
    Integrable (fun x : Plane => μ k i t x * ‖x-centroid (μ k i) t‖^2) volume ∧
      0 ≤ (∫ x : Plane, μ k i t x * ‖x-centroid (μ k i) t‖^2) ∧
      (∫ x : Plane, μ k i t x * ‖x-centroid (μ k i) t‖^2) ≤ (σ*Scales.d q L k/32)^2 ∧
      ‖deriv (centroid (μ k i)) t-
          HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) (centroid (μ k i) t)‖ ≤
        (256/cGap^2)*(Scales.d q L k/Scales.tau q L k) ∧
      ‖deriv (centroid (μ k i)) t-
          HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) (centroid (μ k i) t)‖ ≤
        (256/cGap^2)*(Scales.Gamma q L k/Scales.d q L k) := by
  have hσ : 0<σ:=hc.trans_le hGap
  have hLocalMargin : Scales.h L*σ/4≤δ:=by
    calc
      _≤Scales.h L*1/4:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc1 (Scales.h_pos L).le) (by norm_num)
      _=Scales.h L/4:=by ring
      _≤δ:=hMargin
  have hActual:=TransportedHierarchyCentroidSpeed.correction_bound hT hq hL hScale hδ hδmax
    hσ hc1 hLocalMargin hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    hsupp hμ t ht Z hcarrier hbi hsep hLocal
  have hCoeff : 256/σ^2≤256/cGap^2:=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le hGap 2)
  refine ⟨hActual.1,hActual.2.1,hActual.2.2.1,?_,?_⟩
  · exact hActual.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCoeff
      (div_nonneg (Scales.d_pos q L k).le (Scales.tau_pos q L k).le))
  · exact hActual.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCoeff
      (div_nonneg (Scales.Gamma_pos q L k).le (Scales.d_pos q L k).le))

end EulerLean.Patch.VariableCoreCentroidSpeed
