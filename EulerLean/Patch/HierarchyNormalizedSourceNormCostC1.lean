import EulerLean.Patch.PhysicalHierarchySourceClockCostsC1
import EulerLean.Patch.SourceNormalizedNormCostC1
import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1

/-!
# Actual normalized hierarchy A+B+H+H-squared bound

Source PDF pp.23--24,30--32, (3.11)--(3.12),(4.4). Original canonical
transport, initial finite partition/probability data and honest stopped
geometry produce the physical weighted cost and its genuine integrability.
Actual physical field/gradient regularity and strict receiving margins
supply the normalized literal FULL frozen-i/receiving-j material norms,
ONLY at interior times. The original fixed clock is used on every
contained tin prefix; no normalized duration is mistaken for physical
length. Actual normalized density first moments identify the literal
receiver centers BEFORE transferring genuine integrability to their
actual norm sum. No current norm/jet/center identity, normalized cost
bound or transport certificate is assumed. One-L all-index strict margins
are available separately; construction of stopped histories, rotation and
defect numerical budgets remain open.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceNormCostC1
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem cost_bound {T q L δ c r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hsupp : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hPoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i →
      c*Scales.d q L n ≤ ‖centers (μ n) i t-centers (μ n) j t‖)
    (hSame : ∀ t ∈ Ioo (0 : ℝ) T, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
      IntervalIntegrable (SourceNormalizedNormCostC1.cost (2*r) ε
        (centers (SourceNormalizationExteriorC1.components tin τ d (μ n))) (velocity tin τ d V)) volume 0 S ∧
      (∫ s in 0..S, SourceNormalizedNormCostC1.cost (2*r) ε
        (centers (SourceNormalizationExteriorC1.components tin τ d (μ n))) (velocity tin τ d V) s) ≤
        (65856+131072/c)*Scales.h L^Scales.beta q := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let b := centers (μ n)
  have hdr : 0 < d*r := mul_pos (Scales.d_pos q L n) hr
  have hMarg : 2*(d*r) < δ*Scales.R L n := by
    change 4*(d*r) < δ*Scales.R L n at hMargin
    linarith only [hMargin,hdr]
  obtain ⟨_,_,_,_,hCostI,_,hPrefixes⟩ := PhysicalHierarchySourceClockCostsC1.cost_bound
    hT hT1 hq hL hScale hδ hδmax hc hc1 hdr hnN hMarg ε hε hZ hZ1 hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ hcarrier hCenters hPoint hSame
  have hQual := PhysicalHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax q N n ε
    hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hsupp hμ hcarrier
  intro tin S htin hS hEnd
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg (Scales.tau_pos q L n).le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 (Scales.tau_pos q L n).le,hEnd]⟩
  have hOpenTime (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) S) : time tin τ s ∈ Ioo (0 : ℝ) T := by
    have hl := mul_pos (Scales.tau_pos q L n) hs.1
    have hu := mul_lt_mul_of_pos_left hs.2 (Scales.tau_pos q L n)
    constructor <;> dsimp only [time] <;> linarith only [hl,hu,htin,hEnd]
  have hReceive (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j (time tin τ s)) (d*(2*r))) :
      x ∈ Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
    have hb := Metric.mem_closedBall.mp (hCenters _ (hTime s hs) j)
    have hdistance := Metric.mem_closedBall.mp hx
    have ht := dist_triangle x (b j (time tin τ s)) (Z (time tin τ s)+(Scales.R L n : Plane))
    apply Metric.mem_ball.mpr
    nlinarith only [hb,hdistance,ht,hMarg]
  have hab : tin ≤ tin+τ*S := le_add_of_nonneg_right (mul_nonneg (Scales.tau_pos q L n).le hS)
  have hPrefixI := hCostI.mono_set (show uIcc tin (tin+τ*S) ⊆ uIcc (0 : ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd)
  have hActual := SourceNormalizedNormCostC1.integral_eq q L n (by linarith : 0 < 2*r) hS tin ε b V
    (U := fun s => Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (fun _ _ => Metric.isOpen_ball) (fun s hs => hQual.2.2.2.2 _ (hTime s hs)) hReceive
    hQual.2.1 hQual.2.2.2.1
    (fun s hs j x hx => ⟨hOpenTime s hs,hReceive s (Ioo_subset_Icc_self hs) j x hx⟩)
    (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hPrefixI)
  have hScalar := hPrefixes tin S htin hS hEnd
  have hScalarEq := Scales.ExteriorClockCosts.normalized_integral_eq q L n
    (SourceExteriorNormIdentification.spatialNorm (2*(d*r)) b V)
    (SourceExteriorNormIdentification.materialNorm (2*(d*r)) (fun j => Scales.Gamma q L n*ε j) b V)
    (SourceExteriorNormIdentification.hessianNorm (2*(d*r)) b V) tin S hPrefixI
  have hBound : (∫ s in 0..S, SourceNormalizedNormCostC1.cost (2*r) ε
      (SourceNormalizationJetsC1.centers tin τ d b) (velocity tin τ d V) s) ≤
      (65856+131072/c)*Scales.h L^Scales.beta q := by
    rw [hActual.2]
    have hEq : d*(2*r)=2*(d*r) := by ring
    rw [hEq]
    exact hScalarEq.2.symm.trans_le hScalar.2
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  have hCenterN (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) (j : Fin 4) :
      centers ν j s=SourceNormalizationJetsC1.centers tin τ d b j s :=
    (HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀ htr hTop
      tin s (hTime s hs) (Z (time tin τ s)) δ (hcarrier _ (hTime s hs) n hnN) j).2.2
  have hEqClosed : SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) (velocity tin τ d V) =ᵐ[
      (volume : Measure ℝ).restrict (Icc 0 S)]
      SourceNormalizedNormCostC1.cost (2*r) ε (SourceNormalizationJetsC1.centers tin τ d b) (velocity tin τ d V) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [SourceNormalizedNormCostC1.cost,SourceExteriorNormIdentification.spatialNorm,
      SourceExteriorNormIdentification.hessianNorm,SourceExteriorNormIdentification.materialNorm,
      SourceExteriorNormIdentification.neighborhood,PrescribedExteriorTransport.sourcePointVelocity]
    simp_rw [hCenterN s hs]
  have hNormI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hActual.1).congr hEqClosed.symm)
  have hEqO := hEqClosed.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  refine ⟨hNormI,?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict (by simpa only [uIoc_of_le hS] using hEqO)]
  exact hBound

end EulerLean.Patch.HierarchyNormalizedSourceNormCostC1
