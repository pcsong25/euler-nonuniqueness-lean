import EulerLean.Patch.SourceExteriorNormIdentification
import EulerLean.Patch.NeutralPairCentroidDynamics

/-!
# The literal exterior coefficients for a neutral pair

Source: Lemma3.3, PDF page25 (original rendered page inspected). The
neighborhood is the UNION of the two OPEN balls of radius 2r. A is the
maximum of the actual spatial L-infinity norm and the cross-center
quotient. B freezes either true point velocity -K(b₊-b₋)+V(bᵢ) on the
ENTIRE same neighborhood, and H is its actual spatial-Hessian norm.

Existing extended-norm identities prove finite values and genuine local
L-infinity memberships before toReal is used in estimates. Actual AC
center paths and local smooth V give continuity and L1 of all coefficients
and the full A+B+H+H² budget. The final certificate derives the centroid
AC from the SAME original RLF and exact transport. No numerical small
budget, uniform A bound, support or concentration conclusion is inferred.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairSourceNorms

open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

def crossRatio (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ‖V t (b 0 t) - V t (b 1 t)‖ / ‖b 0 t - b 1 t‖

def spatialNorm (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  max (SourceExteriorNormIdentification.spatialNorm (2 * r) b V t) (crossRatio b V t)

def materialNorm (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  SourceExteriorNormIdentification.materialNorm (2 * r) strengths b V

def hessianNorm (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  SourceExteriorNormIdentification.hessianNorm (2 * r) b V

def budget (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  spatialNorm r b V t + materialNorm r b V t + hessianNorm r b V t + hessianNorm r b V t ^ 2

/-- The two source point velocities have exactly the SAME negative
mutual kernel, for arbitrary center paths, including the kernel's zero value. -/
theorem sourcePointVelocity_eq (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane)
    (t : ℝ) (i : Fin 2) :
    PrescribedExteriorTransport.sourcePointVelocity strengths b V t i =
      -kernel (b 0 t - b 1 t) + V t (b i t) := by
  fin_cases i
  · simp [PrescribedExteriorTransport.sourcePointVelocity, Fin.sum_univ_two, strengths]
  · simp [PrescribedExteriorTransport.sourcePointVelocity, Fin.sum_univ_two, strengths]
    rw [show b 1 t - b 0 t = -(b 0 t - b 1 t) by abel, kernel_neg]

theorem materialNorm_eq_literal (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) :
    materialNorm r b V t =
      (Finset.univ.sup (fun i : Fin 2 => eLpNorm (fun x => materialJacobian (Function.uncurry V)
        (-kernel (b 0 t - b 1 t) + V t (b i t)) (t, x)) ⊤
          ((volume : Measure Plane).restrict
            (SourceExteriorNormIdentification.neighborhood (2 * r) b t)))).toReal := by
  unfold materialNorm SourceExteriorNormIdentification.materialNorm
  simp_rw [sourcePointVelocity_eq]

theorem pair_separation {ell T : ℝ} {b : Fin 2 → ℝ → Plane}
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖b 0 t - b 1 t‖) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, j ≠ i → ell ≤ ‖b i t - b j t‖ := by
  intro t ht i j hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact hsep t ht
  · rw [norm_sub_rev]; exact hsep t ht
  · exact (hne rfl).elim

theorem norms_nonneg (r : ℝ) (b : Fin 2 → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) :
    0 ≤ spatialNorm r b V t ∧ 0 ≤ materialNorm r b V t ∧ 0 ≤ hessianNorm r b V t := by
  have hn := SourceExteriorNormIdentification.norms_nonneg (2 * r) strengths b V t
  exact ⟨hn.1.trans (le_max_left _ _), hn.2.1, hn.2.2⟩

/-- The quotient, with its true nonzero denominator, gives the missing
cross-center estimate. No path through the disjoint receiving balls is used. -/
theorem cross_bound {r t : ℝ} {b : Fin 2 → ℝ → Plane} (V : ℝ → Plane → Plane)
    (hd : b 0 t - b 1 t ≠ 0) :
    ‖V t (b 0 t) - V t (b 1 t)‖ ≤ spatialNorm r b V t * ‖b 0 t - b 1 t‖ :=
  (div_le_iff₀ (norm_pos_iff.mpr hd)).mp (le_max_right _ _)

/-- Actual finite extended norms, independently for EACH frozen direction,
on the whole open receiving union. No totalized infinite norm is used. -/
theorem eLpNorms_lt_top {r t : ℝ} (hr : 0 < r) {b : Fin 2 → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S) :
    eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t)) < ⊤ ∧
    (∀ i : Fin 2, eLpNorm (fun x => materialJacobian (Function.uncurry V)
        (-kernel (b 0 t - b 1 t) + V t (b i t)) (t, x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t)) < ⊤) ∧
    eLpNorm (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t)) < ⊤ := by
  have hh := SourceExteriorNormIdentification.eLpNorms_lt_top (by positivity : 0 < 2 * r)
    strengths hS hV hTube
  simpa only [sourcePointVelocity_eq] using hh

theorem fields_memLp_top {r t : ℝ} (hr : 0 < r) {b : Fin 2 → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S) :
    MemLp (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t)) ∧
    (∀ i : Fin 2, MemLp (fun x => materialJacobian (Function.uncurry V)
        (-kernel (b 0 t - b 1 t) + V t (b i t)) (t, x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t))) ∧
    MemLp (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * r) b t)) := by
  have hh := SourceExteriorNormIdentification.fields_memLp_top (by positivity : 0 < 2 * r)
    strengths hS hV hTube
  simpa only [sourcePointVelocity_eq] using hh

/-- True pointwise bounds on CLOSED receiving balls, stronger than the
source's open-ball bounds, with independent frozen and receiving indices. -/
theorem source_norms_bound {r t : ℝ} (hr : 0 < r) {b : Fin 2 → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S)
    (i j : Fin 2) {x : Plane} (hx : x ∈ Metric.closedBall (b j t) (2 * r)) :
    ‖fderiv ℝ (V t) x‖ ≤ spatialNorm r b V t ∧
      ‖materialJacobian (Function.uncurry V)
        (-kernel (b 0 t - b 1 t) + V t (b i t)) (t, x)‖ ≤ materialNorm r b V t ∧
      ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ hessianNorm r b V t := by
  have hh := SourceExteriorNormIdentification.source_norms_bound (by positivity : 0 < 2 * r)
    strengths hS hV hTube i j hx
  refine ⟨hh.1.trans (le_max_left _ _), ?_, hh.2.2⟩
  change ‖materialJacobian (Function.uncurry V)
    (-kernel (b 0 t - b 1 t) + V t (b i t)) (t, x)‖ ≤
      SourceExteriorNormIdentification.materialNorm (2 * r) strengths b V t
  simpa only [sourcePointVelocity_eq] using hh.2.1

/-- The literal quotient is continuous because ACTUAL separation keeps
its denominator nonzero and local V is evaluated on genuine center graphs. -/
theorem norms_continuous {r T ell : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    {b : Fin 2 → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖b 0 t - b 1 t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S) :
    ContinuousOn (spatialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (materialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (hessianNorm r b V) (Icc (0 : ℝ) T) := by
  have hc := SourceExteriorNormIdentification.source_norms_continuous (by positivity : 0 < 2 * r)
    hT hell strengths hb (pair_separation hsep) hS hV hTube
  have hbc (i : Fin 2) : ContinuousOn (b i) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using (hb i).continuousOn
  have hv (i : Fin 2) : ContinuousOn (fun t => V t (b i t)) (Icc (0 : ℝ) T) :=
    hV.continuousOn.comp (continuousOn_id.prodMk (hbc i))
      (fun t ht => hTube t ht i _ (Metric.mem_closedBall_self (by positivity)))
  have hq : ContinuousOn (crossRatio b V) (Icc (0 : ℝ) T) :=
    ((hv 0).sub (hv 1)).norm.div ((hbc 0).sub (hbc 1)).norm
      (fun t ht => ne_of_gt (hell.trans_le (hsep t ht)))
  exact ⟨fun t ht => Filter.Tendsto.max (hc.1 t ht) (hq t ht), hc.2.1, hc.2.2⟩

theorem norms_measurable_and_integrable {r T ell : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    {b : Fin 2 → ℝ → Plane} (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖b 0 t - b 1 t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S) :
    (AEStronglyMeasurable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (materialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (materialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    Integrable (budget r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have hc := norms_continuous hr hT hell hb hsep hS hV hTube
  have hA : Integrable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.1.integrableOn_compact isCompact_Icc
  have hB : Integrable (materialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.2.1.integrableOn_compact isCompact_Icc
  have hH : Integrable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.2.2.integrableOn_compact isCompact_Icc
  exact ⟨⟨hA.aestronglyMeasurable, hA⟩, ⟨hB.aestronglyMeasurable, hB⟩,
    ⟨hH.aestronglyMeasurable, hH⟩,
    ((hA.add hB).add hH).add ((hc.2.2.pow 2).integrableOn_compact isCompact_Icc)⟩

/-- Reusable actual-data certificate: no center regularity, derivative
bound, coefficient measurability or budget integrability is an input. -/
theorem coefficient_certificates {r T ell : ℝ} (hr : 0 < r) (hT : 0 < T) (hell : 0 < ell)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
      x ∈ Metric.closedBall (ClusterCorrectedTransport.centers μ i t) (2 * r) → (t, x) ∈ S) :
    let b := ClusterCorrectedTransport.centers μ
    let A := spatialNorm r b V
    let B := materialNorm r b V
    let H := hessianNorm r b V
    ContinuousOn A (Icc (0 : ℝ) T) ∧ ContinuousOn B (Icc (0 : ℝ) T) ∧ ContinuousOn H (Icc (0 : ℝ) T) ∧
    AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable (budget r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      (0 ≤ A t ∧ 0 ≤ B t ∧ 0 ≤ H t) ∧
      ‖V t (b 0 t) - V t (b 1 t)‖ ≤ A t * ‖separation μ t‖ ∧
      ∀ i j x, x ∈ Metric.closedBall (b j t) (2 * r) →
        ‖fderiv ℝ (V t) x‖ ≤ A t ∧
        ‖materialJacobian (Function.uncurry V)
          (-kernel (separation μ t) + V t (b i t)) (t, x)‖ ≤ B t ∧
        ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t := by
  have hb (i : Fin 2) : AbsolutelyContinuousOnInterval (ClusterCorrectedTransport.centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (h1 i) (hc i) (hμ i) hu hU hspeed).2.1
  have hn := norms_measurable_and_integrable hr hT.le hell hb hsep hS hV hTube
  have hcont := norms_continuous hr hT.le hell hb hsep hS hV hTube
  refine ⟨hcont.1, hcont.2.1, hcont.2.2, hn.1.1, hn.2.1.1, hn.2.2.1.1, hn.2.2.2, ?_⟩
  intro t ht
  exact ⟨norms_nonneg r _ V t, cross_bound V (norm_pos_iff.mp (hell.trans_le (hsep t ht))),
    fun i j x hx => source_norms_bound hr hS hV (hTube t ht) i j hx⟩

end EulerLean.Patch.NeutralPairSourceNorms
