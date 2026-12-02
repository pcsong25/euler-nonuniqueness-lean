import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.HierarchyExteriorFiniteGradient
import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Scales.ExteriorClockCosts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual remote gradient on one convex normalized configuration region

Source PDF pp.23--24,31,34--35, (3.11),(4.7)--(4.8). Receiver-union
norm bounds alone do not control segments joining distinct centroids.
This selected-time producer uses the ENTIRE original OPEN doubled
configuration ball and its unshifted dilation preimage, a genuine convex
set containing ALL four ACTUAL normalized-density centroids.

The SAME original canonical-total/tag flow and INITIAL finite signed
partition first derive current probability properties and genuine kernel/
gradient rows. The actual physical derivative and its 64*h^beta bound
precede genuine normalized differentiation, with the full tau factor.
Actual normalized source identity is established before differentiating
its spatial slice. BOTH first-weighted integrals precede centroid identity.

The sharp coefficient M=64*tau_n*h^beta is retained for physical integral
budgets; exact scale algebra also gives M<=64*h^2, including n=0. Primary
convex mean value gives the SAME M for ALL points and all centroid pairs.
Only honest current stopped geometry is given. No desired gradient,
Lipschitz/center certificate, time regularity, endpoint jet, rotation/W
budget, phase retuning or stopped-history construction is assumed.
Any closed physical query is legitimate, including a zero horizon.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Genuine whole-region derivative and pairwise remote Lipschitz bounds. -/
theorem gradient_bound {T q L δ : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s ∈ Icc (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) →
        μ k j (time tin (Scales.tau q L n) s) y=0)
    (hCenters : ∀ i, centers (μ n) i (time tin (Scales.tau q L n) s) ∈
      Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField ε ν un
    let U := (fun y : Plane => d • y) ⁻¹' Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
    let M := 64*τ*Scales.h L^Scales.beta q
    0 ≤ M ∧ M ≤ 64*(Scales.h L)^2 ∧ Convex ℝ U ∧
      (∀ i, centers ν i s ∈ U) ∧
      (∀ y ∈ U, DifferentiableAt ℝ (Vn s) y ∧ ‖fderiv ℝ (Vn s) y‖ ≤ M) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖Vn s y-Vn s x‖ ≤ M*‖y-x‖) ∧
      ∀ i j, ‖Vn s (centers ν j s)-Vn s (centers ν i s)‖ ≤ M*‖centers ν j s-centers ν i s‖ := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let t := time tin τ s
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let V := fun u => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j u)
  let Vn := ClusterVarianceDynamics.exteriorField ε ν (velocity tin τ d (fun t => canonicalVelocity (Ω t)))
  let U := (fun y : Plane => d • y) ⁻¹' Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let M := 64*τ*Scales.h L^Scales.beta q
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hp (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk j t ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hSlice : Vn s=velocity tin τ d V s := by
    funext y
    exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε hflow hΩtr μ μ₀
      htr hInit h1 hTop tin s ht y).2.2.2.2
  have hConvex : Convex ℝ U := (convex_ball _ _).smul_preimage d
  have hInside (i : Fin 4) : centers ν i s ∈ U := by
    have hbn := (HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀
      htr hTop tin s ht Z δ (hcarrier n hnN) i).2.2
    rw [hbn]
    change d • (d⁻¹ • centers (μ n) i t) ∈ Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    apply Metric.mem_ball.mpr
    have hi := Metric.mem_closedBall.mp (hCenters i)
    have hWidth := mul_pos hδ (Scales.R_pos L n)
    linarith
  have hGrad (y : Plane) (hy : y ∈ U) :
      DifferentiableAt ℝ (Vn s) y ∧ ‖fderiv ℝ (Vn s) y‖ ≤ M := by
    have hPhysical := HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN ε hε
      (fun k j => μ k j t) Z (d • y) (fun k hk j => (hp k hk j).1)
      (fun k hk j => (hp k hk j).2.1) (fun k hk j => (hp k hk j).2.2.trans (hmass k hk j))
      hcarrier (Metric.ball_subset_closedBall hy)
    have hD : HasFDerivAt (V t) (spatialJacobian (Function.uncurry V) (t,d • y)) (d • y) :=
      hPhysical.2.1.differentiableAt.hasFDerivAt
    have hN := SourceNormalizationJetsC1.hasFDerivAt_velocity hd tin τ V (s,y) hD
    have hActual : HasFDerivAt (Vn s)
        (τ • spatialJacobian (Function.uncurry V) (t,d • y)) y := by
      rw [hSlice]
      exact hN
    refine ⟨hActual.differentiableAt,?_⟩
    rw [hActual.fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
    calc
      _ ≤ τ*(64*Scales.h L^Scales.beta q) := mul_le_mul_of_nonneg_left hPhysical.2.2 hτ.le
      _ = M := by dsimp only [M]; ring
  have hLip (x : Plane) (hx : x ∈ U) (y : Plane) (hy : y ∈ U) :
      ‖Vn s y-Vn s x‖ ≤ M*‖y-x‖ :=
    hConvex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hGrad y hy).1)
      (fun y hy => (hGrad y hy).2) hx hy
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hτ.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le,?_,hConvex,hInside,hGrad,hLip,
    fun i j => hLip _ (hInside i) _ (hInside j)⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq,←Real.rpow_natCast (Scales.h L) 2]
  simpa only [mul_one] using!
    mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one
      (Scales.L_pos_of_log_eight_le hL).le (Scales.alpha_pos hq).le n)
      (Real.rpow_pos_of_pos (Scales.h_pos L) (2:ℝ)).le

end EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
