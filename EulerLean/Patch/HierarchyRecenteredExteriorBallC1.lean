import EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Patch.SourceMeanCenter
import Mathlib.Analysis.Convex.Combination

/-!
# Genuine recentered source ball for the actual hierarchy exterior

Frozen source PDF pp.23--24,31,53, (3.11),(4.1),(5.20). The common
spatial ball used by the projected exterior comparison is centered at the
ACTUAL arithmetic mean of the normalized probability centroids. Honest
physical centroid localization places its physical image in the same
closed macroball. The STRICT static margin 2*d_n<delta*R_n then puts
every point of the RECENTERED CLOSED radius-two ball in the physical OPEN
doubled configuration ball, before using any exterior derivative estimate.

The SAME original transport, initial Top data and actual current carriers
derive BOTH weighted first moments before centroid and mean scaling. No
initial compactness or joint tag measurability is additionally required by
this selected-slice argument. The existing actual whole-region REMOTE
gradient theorem then supplies genuine spatial differentiability, the
sharp 64*tau*h^beta cap and a common-ball Lipschitz estimate. The entire
observed four-tag configuration is removed; same-index companions are
not counted again. The mean is frozen at the queried time, with no frame
velocity or time reparametrization.

The existing one-L receiver theorem at r=1/2 gives the exact stronger
margin simultaneously for ALL indices, retaining every old scale margin
and fixing L before any cutoff/history/time. Tiny receiving radii alone
are not used to infer this common-ball containment. No relative-history
field envelope, phase/crossing or joint time infinity is asserted.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyRecenteredExteriorBallC1
open Set MeasureTheory Euler ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal

/-- One original large scale works for the full common radius-two ball. -/
theorem exists_one_large_L {q B ε δ : ℝ} (hq : 3 ≤ q) (hB : 0 ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
      (∀ n : ℕ, 2*Scales.d q L n<δ*Scales.R L n) ∧ Scales.ScaleMarginsAt q L ∧
      (∀ m ∈ degrees, Scales.varianceMarginSup q L m < ε) ∧ Scales.distanceMarginSup q L < ε ∧
      (∑' n : ℕ, Scales.tau q L n*(1+Scales.ell q L n)) < ε ∧
      (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) := by
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVariance,hDistance,hTime,hBox⟩ :=
    NormalizedSourceReceiverGeometry.exists_one_large_L (r := (1/2 : ℝ))
      hq hB hε hδ (by norm_num) degrees L₀
  refine ⟨L,hLower,hL8,hL2,?_,hMargins,hVariance,hDistance,hTime,hBox⟩
  intro n
  nlinarith only [hMargin n]

/-- The actual four-component arithmetic mean stays in the same macroball. -/
theorem mean_mem_closedBall {b : Fin 4 → ℝ → Plane} {t : ℝ} {z : Plane} {R : ℝ}
    (hb : ∀ i, b i t ∈ Metric.closedBall z R) :
    SourceMeanCenter.mean b t ∈ Metric.closedBall z R := by
  have hh := (convex_closedBall z R).centerMass_mem
    (t := (Finset.univ : Finset (Fin 4))) (w := fun _ => (1 : ℝ))
    (z := fun i => b i t) (by intro i hi; norm_num)
    (by norm_num) (by intro i hi; exact hb i)
  simpa [Finset.centerMass,SourceMeanCenter.mean] using hh

/-- True moments and mean scaling precede containment and actual exterior FD. -/
theorem bounds {T q L δ : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 2*Scales.d q L n<δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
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
    let t := time tin τ s
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField ε ν un
    let m := SourceMeanCenter.center ν s
    let H := fun x => Vn s (m+x)
    let M := 64*τ*Scales.h L^Scales.beta q
    (∀ i, Integrable (fun x : Plane => μ n i t x • x) volume ∧
      Integrable (fun y : Plane => ν i s y • y) volume ∧
      centers ν i s=d⁻¹ • centers (μ n) i t) ∧
      d • m=SourceMeanCenter.center (μ n) t ∧
      d • m ∈ Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n) ∧
      (∀ x ∈ Metric.closedBall (0 : Plane) 2,
        d • (m+x) ∈ Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)) ∧
      (∀ x ∈ Metric.closedBall (0 : Plane) 2,
        DifferentiableAt ℝ H x ∧ ‖fderiv ℝ H x‖ ≤ M) ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) 2, ∀ y ∈ Metric.closedBall (0 : Plane) 2,
        ‖H y-H x‖ ≤ M*‖y-x‖ := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let t := time tin τ s
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let Vn := ClusterVarianceDynamics.exteriorField ε ν (velocity tin τ d (fun t => canonicalVelocity (Ω t)))
  let m := SourceMeanCenter.center ν s
  let H := fun x => Vn s (m+x)
  let M := 64*τ*Scales.h L^Scales.beta q
  have hd : 0<d:=Scales.d_pos q L n
  have hMoments (i : Fin 4) : Integrable (fun x : Plane => μ n i t x • x) volume ∧
      Integrable (fun y : Plane => ν i s y • y) volume ∧
      centers ν i s=d⁻¹ • centers (μ n) i t :=
    HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀
      htr hTop tin s ht Z δ (hcarrier n hnN) i
  have hMean : m=d⁻¹ • SourceMeanCenter.center (μ n) t := by
    simp only [m,SourceMeanCenter.center,SourceMeanCenter.mean]
    simp_rw [(hMoments _).2.2]
    rw [←Finset.smul_sum,smul_smul,smul_smul,mul_comm]
  have hPhysicalMean : d • m=SourceMeanCenter.center (μ n) t := by
    rw [hMean,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hMeanBall : d • m ∈ Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n) := by
    rw [hPhysicalMean]
    exact mean_mem_closedBall hCenters
  have hInside (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) 2) :
      d • (m+x) ∈ Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
    apply Metric.mem_ball.mpr
    have hxN : ‖x‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    have hDis : dist (d • (m+x)) (d • m)≤2*d := by
      rw [dist_eq_norm,smul_add,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
      nlinarith only [mul_le_mul_of_nonneg_left hxN hd.le]
    have hTri:=dist_triangle (d • (m+x)) (d • m) (Z+(Scales.R L n : Plane))
    have hmB:=Metric.mem_closedBall.mp hMeanBall
    linarith only [hTri,hDis,hmB,hMargin]
  have hOld:=HierarchyNormalizedSourceConvexGradient.gradient_bound hq hL hScale hδ hδmax hnN ε hε
    hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht Z hcarrier hCenters
  have hGrad (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) 2) :
      DifferentiableAt ℝ H x ∧ ‖fderiv ℝ H x‖≤M := by
    have hG:=hOld.2.2.2.2.1 (m+x) (hInside x hx)
    have hD:=hG.1.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add m)
    have hActual : HasFDerivAt H (fderiv ℝ (Vn s) (m+x)) x := by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using hD
    exact ⟨hActual.differentiableAt,by rw [hActual.fderiv];exact hG.2⟩
  refine ⟨hMoments,hPhysicalMean,hMeanBall,hInside,hGrad,?_⟩
  intro x hx y hy
  have hLip:=hOld.2.2.2.2.2.1 (m+x) (hInside x hx) (m+y) (hInside y hy)
  simpa only [add_sub_add_left_eq_sub] using hLip

end EulerLean.Patch.HierarchyRecenteredExteriorBallC1
