import EulerLean.Foundation.CompactBallEssentialNorm
import EulerLean.Patch.SourceExteriorSourceNorms

/-!
# The literal open-union source norms and their compact identification

Source: Lemma 3.2, PDF page 24. The neighborhood is the UNION of all
open receiving balls; instantiate the radius below with 2*r for the
paper's N(s). A and H are the actual L-infinity norms on this union.
B is the finite maximum over all frozen point velocities of the actual
material-Jacobian L-infinity norms on the ENTIRE same union. The frozen
direction and receiving ball have independent indices.

Actual local smoothness proves continuity of every derivative field on
the closed receiving balls. The proved open-essential/closed-maximum
identity then establishes finiteness before the real-valued norms are
identified with the compact coefficients. Their actual continuity,
measurability, integrability and derivative bounds follow. The source
numerical budget is not inferred or altered.
-/

noncomputable section
namespace EulerLean.Patch.SourceExteriorNormIdentification

open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def neighborhood (r : ℝ) (b : ι → ℝ → Plane) (t : ℝ) : Set Plane :=
  ⋃ j, Metric.ball (b j t) r

def spatialNorm (r : ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  (eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
    ((volume : Measure Plane).restrict (neighborhood r b t))).toReal

def hessianNorm (r : ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  (eLpNorm (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
    ((volume : Measure Plane).restrict (neighborhood r b t))).toReal

def materialNorm (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  (Finset.univ.sup (fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)) ⊤
      ((volume : Measure Plane).restrict (neighborhood r b t)))).toReal

/-- Real derivative fields are continuous on EVERY closed receiving ball,
with independent frozen and receiving indices for the material field. -/
theorem field_continuity {r t : ℝ} (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    (∀ j, ContinuousOn (fun x => spatialJacobian (Function.uncurry V) (t, x))
      (Metric.closedBall (b j t) r)) ∧
    (∀ i j, ContinuousOn (fun x => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x))
        (Metric.closedBall (b j t) r)) ∧
    (∀ j, ContinuousOn (fun x => spatialHessian (Function.uncurry V) (t, x))
      (Metric.closedBall (b j t) r)) := by
  have hJ := SourceExteriorNormRegularity.contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hH := SourceExteriorNormRegularity.continuousOn_spatialHessian hS hV
  have hp (j : ι) : ContinuousOn (fun x : Plane => (t, x)) (Metric.closedBall (b j t) r) :=
    continuousOn_const.prodMk continuousOn_id
  refine ⟨fun j => hJ.continuousOn.comp (hp j) (hTube j), ?_,
    fun j => hH.comp (hp j) (hTube j)⟩
  intro i j
  exact (hDJ.2.continuousOn.comp (hp j) (hTube j)).clm_apply continuousOn_const

/-- Exact extended-norm identities prove finite compact values BEFORE
the source real-valued coefficients are used. -/
theorem eLpNorms_eq_closed {r t : ℝ} (hr : 0 < r) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) =
      ENNReal.ofReal (SourceExteriorNormRegularity.spatialNorm r b V t) ∧
    Finset.univ.sup (fun i => eLpNorm (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)) ⊤
          ((volume : Measure Plane).restrict (neighborhood r b t))) =
      ENNReal.ofReal (SourceExteriorSourceNorms.materialNorm r ε b V t) ∧
    eLpNorm (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) =
      ENNReal.ofReal (SourceExteriorNormRegularity.hessianNorm r b V t) := by
  have hc := field_continuity ε hS hV hTube
  have hA := CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq
    (b := fun j => b j t) (f := fun x => spatialJacobian (Function.uncurry V) (t, x)) hr hc.1
  have hB := CompactBallEssentialNorm.max_eLpNorm_top_iUnion_balls_eq
    (b := fun j => b j t) (F := fun i x => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)) hr hc.2.1
  have hH := CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq
    (b := fun j => b j t) (f := fun x => spatialHessian (Function.uncurry V) (t, x)) hr hc.2.2
  simp only [CompactBallEssentialNorm.closedBallsNorm] at hA hH
  simp_rw [CompactBallEssentialNorm.closedBallNorm_eq_offset] at hA hB hH
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neighborhood, SourceExteriorNormRegularity.spatialNorm,
      SourceExteriorNormRegularity.coefficient, ENNReal.ofReal_coe_nnreal] using hA
  · simpa only [neighborhood, SourceExteriorSourceNorms.materialNorm,
      SourceExteriorNormRegularity.coefficient, ENNReal.ofReal_coe_nnreal] using hB
  · simpa only [neighborhood, SourceExteriorNormRegularity.hessianNorm,
      SourceExteriorNormRegularity.coefficient, ENNReal.ofReal_coe_nnreal] using hH

theorem eLpNorms_lt_top {r t : ℝ} (hr : 0 < r) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) < ⊤ ∧
    (∀ i, eLpNorm (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)) ⊤
          ((volume : Measure Plane).restrict (neighborhood r b t)) < ⊤) ∧
    eLpNorm (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) < ⊤ := by
  have heq := eLpNorms_eq_closed hr ε hS hV hTube
  refine ⟨by rw [heq.1]; exact ENNReal.ofReal_lt_top, ?_,
    by rw [heq.2.2]; exact ENNReal.ofReal_lt_top⟩
  intro i
  exact (Finset.le_sup (f := fun j => eLpNorm (fun x => materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity ε b V t j) (t, x)) ⊤
      ((volume : Measure Plane).restrict (neighborhood r b t))) (Finset.mem_univ i)).trans_lt
        (by rw [heq.2.1]; exact ENNReal.ofReal_lt_top)

/-- Actual restricted L-infinity membership, including genuine
measurability of each derivative field, rather than just finite raw norms. -/
theorem fields_memLp_top {r t : ℝ} (hr : 0 < r) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    MemLp (fun x => spatialJacobian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) ∧
    (∀ i, MemLp (fun x => materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)) ⊤
          ((volume : Measure Plane).restrict (neighborhood r b t))) ∧
    MemLp (fun x => spatialHessian (Function.uncurry V) (t, x)) ⊤
        ((volume : Measure Plane).restrict (neighborhood r b t)) := by
  have hc := field_continuity ε hS hV hTube
  have hfinite := eLpNorms_lt_top hr ε hS hV hTube
  have hN : MeasurableSet (neighborhood r b t) :=
    (isOpen_iUnion (fun j => Metric.isOpen_ball)).measurableSet
  have hA := ContinuousOn.iUnion_of_isOpen
    (fun j => (hc.1 j).mono Metric.ball_subset_closedBall) (fun j => Metric.isOpen_ball)
  have hB (i : ι) := ContinuousOn.iUnion_of_isOpen
    (fun j => (hc.2.1 i j).mono Metric.ball_subset_closedBall) (fun j => Metric.isOpen_ball)
  have hH := ContinuousOn.iUnion_of_isOpen
    (fun j => (hc.2.2 j).mono Metric.ball_subset_closedBall) (fun j => Metric.isOpen_ball)
  exact ⟨⟨hA.aestronglyMeasurable hN, hfinite.1⟩,
    fun i => ⟨(hB i).aestronglyMeasurable hN, hfinite.2.1 i⟩,
    ⟨hH.aestronglyMeasurable hN, hfinite.2.2⟩⟩

theorem norms_eq_closed {r t : ℝ} (hr : 0 < r) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    spatialNorm r b V t = SourceExteriorNormRegularity.spatialNorm r b V t ∧
      materialNorm r ε b V t = SourceExteriorSourceNorms.materialNorm r ε b V t ∧
      hessianNorm r b V t = SourceExteriorNormRegularity.hessianNorm r b V t := by
  have heq := eLpNorms_eq_closed hr ε hS hV hTube
  have hAH := SourceExteriorNormRegularity.source_norms_nonneg r ε b V t
  have hB := SourceExteriorSourceNorms.materialNorm_nonneg r ε b V t
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg ENNReal.toReal heq.1).trans (ENNReal.toReal_ofReal hAH.1)
  · exact (congrArg ENNReal.toReal heq.2.1).trans (ENNReal.toReal_ofReal hB)
  · exact (congrArg ENNReal.toReal heq.2.2).trans (ENNReal.toReal_ofReal hAH.2.2)

theorem norms_nonneg (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) (t : ℝ) :
    0 ≤ spatialNorm r b V t ∧ 0 ≤ materialNorm r ε b V t ∧ 0 ≤ hessianNorm r b V t :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩

/-- All frozen material directions are controlled at all receiving balls
by the LITERAL source open-union norms. -/
theorem source_norms_bound {r t : ℝ} (hr : 0 < r) (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S)
    (i j : ι) {x : Plane} (hx : x ∈ Metric.closedBall (b j t) r) :
    ‖spatialJacobian (Function.uncurry V) (t, x)‖ ≤ spatialNorm r b V t ∧
      ‖materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)‖ ≤ materialNorm r ε b V t ∧
      ‖spatialHessian (Function.uncurry V) (t, x)‖ ≤ hessianNorm r b V t := by
  have heq := norms_eq_closed hr ε hS hV hTube
  have hAH := SourceExteriorNormRegularity.source_norms_bound ε hS hV hTube j hx
  have hB := SourceExteriorSourceNorms.materialJacobian_le_materialNorm ε hS hV hTube i j hx
  rw [heq.1, heq.2.1, heq.2.2]
  exact ⟨hAH.1, hB, hAH.2.2⟩

theorem source_norms_continuous {r T ell : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    ContinuousOn (spatialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (materialNorm r ε b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (hessianNorm r b V) (Icc (0 : ℝ) T) := by
  have hc := SourceExteriorSourceNorms.source_norms_continuous hr.le hT hell ε hb hsep hS hV hTube
  exact ⟨hc.1.congr (fun t ht => (norms_eq_closed hr ε hS hV (hTube t ht)).1),
    hc.2.1.congr (fun t ht => (norms_eq_closed hr ε hS hV (hTube t ht)).2.1),
    hc.2.2.congr (fun t ht => (norms_eq_closed hr ε hS hV (hTube t ht)).2.2)⟩

theorem source_norms_measurable_and_integrable {r T ell : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    (AEStronglyMeasurable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T))) ∧
    (AEStronglyMeasurable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T))) := by
  have hc := source_norms_continuous hr hT hell ε hb hsep hS hV hTube
  have hA : Integrable (spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.1.integrableOn_compact isCompact_Icc
  have hB : Integrable (materialNorm r ε b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.2.1.integrableOn_compact isCompact_Icc
  have hH : Integrable (hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hc.2.2.integrableOn_compact isCompact_Icc
  exact ⟨⟨hA.aestronglyMeasurable, hA⟩, ⟨hB.aestronglyMeasurable, hB⟩,
    ⟨hH.aestronglyMeasurable, hH⟩⟩

end EulerLean.Patch.SourceExteriorNormIdentification
