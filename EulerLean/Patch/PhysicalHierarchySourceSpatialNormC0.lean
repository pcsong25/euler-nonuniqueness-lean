import EulerLean.Patch.PhysicalHierarchyClosedSpatialContinuity
import EulerLean.Patch.SourceExteriorSpatialNormC0
import EulerLean.Patch.CanonicalCentroidC1

/-!
# Literal closed spatial source norms of the actual REMOTE hierarchy field

Source PDF pp.24,30--32. Every other-index/all-four signed canonical tag
is retained through the inclusive physical cutoff. The ENTIRE observed
configuration is excluded; no same-index companions are inserted.

Actual transported initial one/Top data and configuration carriers first
produce every closed physical spatial jet. Fixed currying identities
give the ORIGINAL spatial Jacobian/Hessian C0. All FOUR receiver points
are localized in the original configuration ball. The strict geometric
margin 2r<delta*R_n and the triangle inequality DERIVE inclusion of every
closed2r receiver in the original OPEN doubled configuration tube.

Only then do the actual open-union source A/H gain RAW extended-norm
finiteness/compact identities, genuine L-infinity membership, actual
spatial derivative witnesses and pointwise closed-ball caps. Closed-time
compact-max continuity gives genuine L1 of A, H and H squared, without a
numerical budget. The actual-centroid corollary derives all four center
continuities from SAME original canonical transport and INITIAL data.

Everything remains on the ORIGINAL physical clock/in the original
physical coordinates. No normalized moving-frame subtraction, second
reference derivative, supplied field/norm/jet regularity, temporal
infinity, material endpoint jet, B certificate, budget or simultaneous
stopped-history producer is assumed or claimed. The reference continuity
and current stopped localization/carriers remain honest geometric inputs.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchySourceSpatialNormC0
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open scoped ENNReal Topology

theorem properties {T L δ r : ℝ} (hT : 0 ≤ T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hr : 0 < r)
    (q : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ) (hmargin : 2*r < δ*Scales.R L n)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (b : Fin 4 → ℝ → Plane) (hb : ∀ j, ContinuousOn (b j) (Icc (0 : ℝ) T))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, b j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
    let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
    let τ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) T)
    ContinuousOn A (Icc (0 : ℝ) T) ∧ ContinuousOn H (Icc (0 : ℝ) T) ∧
      Integrable A τ ∧ Integrable H τ ∧ Integrable (fun t => H t^2) τ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) < ⊤ ∧
        eLpNorm (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) < ⊤ ∧
        eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) =
          ENNReal.ofReal (SourceExteriorNormRegularity.spatialNorm (2*r) b V t) ∧
        eLpNorm (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) =
          ENNReal.ofReal (SourceExteriorNormRegularity.hessianNorm (2*r) b V t) ∧
        MemLp (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
        MemLp (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
        ∀ j x, x ∈ Metric.closedBall (b j t) (2*r) →
          HasFDerivAt (V t) (spatialJacobian (Function.uncurry V) (t,x)) x ∧
          HasFDerivAt (fun y => spatialJacobian (Function.uncurry V) (t,y))
            (spatialHessian (Function.uncurry V) (t,x)) x ∧
          ‖spatialJacobian (Function.uncurry V) (t,x)‖ ≤ A t ∧
          ‖spatialHessian (Function.uncurry V) (t,x)‖ ≤ H t := by
  let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let U (t : ℝ) := Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  have hClosed := PhysicalHierarchyClosedSpatialContinuity.continuous_spatial_jets
    hT hL hδ hδmax q N n ε hZ hflow μ μ₀ htr h1 hTop hcarrier
  have hJets := SpatialJetContinuity.continuousOn_field_gradient_hessian
    (f := fun p : ℝ × Plane => V p.1 p.2) hClosed.2
  have hG : ContinuousOn (spatialJacobian (Function.uncurry V))
      {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1} := hJets.2.1
  have hH : ContinuousOn (spatialHessian (Function.uncurry V))
      {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1} := hJets.2.2
  have hTube (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) : x ∈ U t := by
    have htri := dist_triangle x (b j t) (Z t+(Scales.R L n : Plane))
    have hxb := Metric.mem_closedBall.mp hx
    have hbZ := Metric.mem_closedBall.mp (hlocal t ht j)
    change dist x (Z t+(Scales.R L n : Plane)) < 2*δ*Scales.R L n
    linarith
  have hh := SourceExteriorSpatialNormC0.properties (mul_pos (by norm_num) hr) hb
    (fun _ _ => Metric.isOpen_ball) hClosed.1 hG hH hTube
  exact ⟨hh.1,hh.2.1,hh.1.integrableOn_compact isCompact_Icc,
    hh.2.1.integrableOn_compact isCompact_Icc,(hh.2.1.pow 2).integrableOn_compact isCompact_Icc,hh.2.2⟩

theorem centroid_coefficients {T L δ r : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hr : 0 < r)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hmargin : 2*r < δ*Scales.R L n)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ j, HasCompactSupport (μ₀ n j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centroid (μ n j) t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let b (j : Fin 4) := centroid (μ n j)
    let A := SourceExteriorNormIdentification.spatialNorm (2*r) b V
    let H := SourceExteriorNormIdentification.hessianNorm (2*r) b V
    let τ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) T)
    ContinuousOn A (Icc (0 : ℝ) T) ∧ ContinuousOn H (Icc (0 : ℝ) T) ∧
      Integrable A τ ∧ Integrable H τ ∧ Integrable (fun t => H t^2) τ ∧
      ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t ∧ 0 ≤ H t ∧
        ∀ j x, x ∈ Metric.closedBall (b j t) (2*r) →
          HasFDerivAt (V t) (spatialJacobian (Function.uncurry V) (t,x)) x ∧
          HasFDerivAt (fun y => spatialJacobian (Function.uncurry V) (t,y))
            (spatialHessian (Function.uncurry V) (t,x)) x ∧
          ‖spatialJacobian (Function.uncurry V) (t,x)‖ ≤ A t ∧
          ‖spatialHessian (Function.uncurry V) (t,x)‖ ≤ H t := by
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    have hh := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr n hnN j)
      (memLp_one_iff_integrable.mp (h1 n hnN j)) (hc j) (hμ j)
    simpa only [uIcc_of_le hT.le] using hh.2.1.continuousOn
  have hh := properties hT.le hL hδ hδmax hr q N n ε hmargin hZ
    (fun j => centroid (μ n j)) hb hlocal hflow μ μ₀ htr h1 hTop hcarrier
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,
    fun t ht => ⟨ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,(hh.2.2.2.2.2 t ht).2.2.2.2.2.2⟩⟩

end EulerLean.Patch.PhysicalHierarchySourceSpatialNormC0
