import EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Patch.TransportedCentroidContinuity

/-!
# Actual normalized hierarchy spatial source bounds

Source PDF pp.23--24,30--35, (3.11)--(3.12),(4.4). The ORIGINAL
canonical-total/tag flow and INITIAL signed partition identify the
literal unit-epsilon normalized exterior as the actual field of ALL
OTHER indices, excluding the ENTIRE observed four-component cluster.
The same probability-density normalization gives its ACTUAL centroids.

Actual own-centroid carriers are derived from the stopped configuration
carriers/localization, before strong L1 transport proves centroid C0.
Genuine closed spatial smoothness and receiving-ball containment supply
raw L-infinity finiteness BEFORE real norm conversion and exact tau,
tau*d scaling. Existing physical bounds include n=0. Exact scale algebra
and R_n^alpha,R_n^(6alpha)<=1 then give An<=64*h^2, Hn<=256*h^3 at
EVERY closed normalized time, on the literal union of radius-2r balls.

The fixed L and strict 4*d_n*r margin may be supplied simultaneously for
ALL indices by the existing one-L receiver-geometry producer. No cutoff-
dependent constant, desired norm/center/regularity, initial total norm,
material/same-index gap, Omega/W certificate, endpoint time jet, temporal
infinity, future carrier or stopped-history construction is an input.
Zero physical/normalized durations are covered; all clocks stay original.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Actual source norms about actual normalized-density centroids, including n=0. -/
theorem norm_bounds {T q L δ r : ℝ} (hT : 0 ≤ T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hr : 0 < r)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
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
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, centers (μ n) i t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    ∀ tin S : ℝ, 0 ≤ tin → 0 ≤ S → tin+τ*S ≤ T →
      let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
      let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
      let Vn := ClusterVarianceDynamics.exteriorField ε ν un
      let bn := centers ν
      ∀ s ∈ Icc (0 : ℝ) S,
        eLpNorm (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) bn s)) < ⊤ ∧
        eLpNorm (fun y => spatialHessian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) bn s)) < ⊤ ∧
        0 ≤ SourceExteriorNormIdentification.spatialNorm (2*r) bn Vn s ∧
        SourceExteriorNormIdentification.spatialNorm (2*r) bn Vn s ≤ 64*(Scales.h L)^2 ∧
        0 ≤ SourceExteriorNormIdentification.hessianNorm (2*r) bn Vn s ∧
        SourceExteriorNormIdentification.hessianNorm (2*r) bn Vn s ≤ 256*(Scales.h L)^3 := by
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let b := centers (μ n)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hdr : 0 < d*r := mul_pos hd hr
  have hMarg : 2*(d*r) < δ*Scales.R L n := by
    change 4*(d*r) < δ*Scales.R L n at hMargin
    linarith only [hMargin,hdr]
  have hOwn (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b i t) (2*δ*Scales.R L n) → μ n i t y=0 := by
    filter_upwards [hcarrier t ht n hnN i] with y hy hout
    apply hy
    intro hyC
    apply hout
    apply Metric.mem_closedBall.mpr
    calc
      dist y (b i t) ≤ dist y (Z t+(Scales.R L n : Plane))+dist (Z t+(Scales.R L n : Plane)) (b i t) := dist_triangle _ _ _
      _ ≤ δ*Scales.R L n+δ*Scales.R L n :=
        add_le_add hyC (by rw [dist_comm]; exact hCenters t ht i)
      _ = _ := by ring
  have hb (i : Fin 4) : ContinuousOn (b i) (Icc (0 : ℝ) T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid
        (mul_nonneg (mul_nonneg (by norm_num) hδ) (Scales.R_pos L n).le) hflow (htr n hnN i) (h1 n hnN i)
        (hTop n hnN i) (hmass n hnN i) (hOwn i))
  have hPhysical := PhysicalHierarchySourceSpatialBounds.norm_bounds hT hq hL hScale hδ hδmax hdr
    hnN ε hε hMarg hZ b hb hCenters hflow μ μ₀ htr h1 hTop hpos hmass hcarrier
  have hQual := PhysicalHierarchyClosedSpatialContinuity.continuous_spatial_jets
    hT hL hδ hδmax q N n ε hZ hflow μ μ₀ htr h1 hTop hcarrier
  have hα : 0 < Scales.alpha q := Scales.alpha_pos hq
  have hL0 := (Scales.L_pos_of_log_eight_le hL).le
  have hAG : τ*Scales.h L^Scales.beta q ≤ (Scales.h L)^2 := by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq,← Real.rpow_natCast (Scales.h L) 2]
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one hL0 (Scales.alpha_pos hq).le n)
        (Real.rpow_pos_of_pos (Scales.h_pos L) (2:ℝ)).le
  have hHG : τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)) ≤ (Scales.h L)^3 := by
    rw [Scales.ExteriorClockCosts.hessian_instantaneous_clock_eq hq,← Real.rpow_natCast (Scales.h L) 3]
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one hL0
        (by positivity : 0 ≤ 6*Scales.alpha q) n)
        (Real.rpow_pos_of_pos (Scales.h_pos L) (3:ℝ)).le
  intro tin S htin hS hEnd
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let Vsn := velocity tin τ d V
  let Vn := ClusterVarianceDynamics.exteriorField ε ν (velocity tin τ d (fun t => canonicalVelocity (Ω t)))
  intro s hs
  have ht : time tin τ s ∈ Icc (0 : ℝ) T := by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hReceive (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j (time tin τ s)) (d*(2*r))) :
      x ∈ Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane)) (2*δ*Scales.R L n) := by
    apply Metric.mem_ball.mpr
    have htri := dist_triangle x (b j (time tin τ s)) (Z (time tin τ s)+(Scales.R L n : Plane))
    have hxb := Metric.mem_closedBall.mp hx
    have hbZ := Metric.mem_closedBall.mp (hCenters _ ht j)
    nlinarith only [htri,hxb,hbZ,hMarg]
  have hNorms := SourceNormalizationNormsC1.spatial_norms (τ := τ) hd (Scales.Gamma_pos q L n) rfl
    (by positivity : 0 < 2*r) tin s b V Metric.isOpen_ball (hQual.1 _ ht) hReceive
  have hSlice : Vn s=Vsn s := by
    funext y
    exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε hflow hΩtr μ μ₀
      htr hInit h1 hTop tin s ht y).2.2.2.2
  have hbn (j : Fin 4) : centers ν j s=SourceNormalizationJetsC1.centers tin τ d b j s :=
    (HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀ htr hTop
      tin s ht (Z (time tin τ s)) δ (hcarrier _ ht n hnN) j).2.2
  have hJ : (fun y => spatialJacobian (Function.uncurry Vn) (s,y))=
      (fun y => spatialJacobian (Function.uncurry Vsn) (s,y)) := by
    change fderiv ℝ (Vn s)=fderiv ℝ (Vsn s)
    rw [hSlice]
  have hH : (fun y => spatialHessian (Function.uncurry Vn) (s,y))=
      (fun y => spatialHessian (Function.uncurry Vsn) (s,y)) := by
    change fderiv ℝ (fderiv ℝ (Vn s))=fderiv ℝ (fderiv ℝ (Vsn s))
    rw [hSlice]
  have hN : SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s=
      SourceExteriorNormIdentification.neighborhood (2*r) (SourceNormalizationJetsC1.centers tin τ d b) s := by
    dsimp only [SourceExteriorNormIdentification.neighborhood]
    simp_rw [hbn]
  have hAeq : SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn s=
      τ*SourceExteriorNormIdentification.spatialNorm (2*(d*r)) b V (time tin τ s) := by
    dsimp only [SourceExteriorNormIdentification.spatialNorm]
    rw [hJ,hN]
    have hh := hNorms.2.2.2.2.2.2.2.2.2.2.1
    rw [show d*(2*r)=2*(d*r) by ring] at hh
    exact hh
  have hHeq : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s=
      (τ*d)*SourceExteriorNormIdentification.hessianNorm (2*(d*r)) b V (time tin τ s) := by
    dsimp only [SourceExteriorNormIdentification.hessianNorm]
    rw [hH,hN]
    have hh := hNorms.2.2.2.2.2.2.2.2.2.2.2
    rw [show d*(2*r)=2*(d*r) by ring] at hh
    exact hh
  have hP := hPhysical.2.2.2.1 _ ht
  refine ⟨?_,?_,ENNReal.toReal_nonneg,?_,ENNReal.toReal_nonneg,?_⟩
  · rw [hJ,hN]
    exact hNorms.2.2.1
  · rw [hH,hN]
    exact hNorms.2.2.2.1
  · rw [hAeq]
    calc
      _ ≤ τ*(64*Scales.h L^Scales.beta q) := mul_le_mul_of_nonneg_left hP.2.1 hτ.le
      _ = 64*(τ*Scales.h L^Scales.beta q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAG (by norm_num)
  · rw [hHeq]
    calc
      _ ≤ (τ*d)*(256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))) :=
        mul_le_mul_of_nonneg_left hP.2.2.2 (mul_nonneg hτ.le hd.le)
      _ = 256*(τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHG (by norm_num)

end EulerLean.Patch.HierarchyNormalizedSourceSpatialBounds
