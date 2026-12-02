import EulerLean.Patch.SourceMeanCenter
import EulerLean.Patch.MaterialStreamHessian
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Bornology.Real

/-!
# Actual compact exterior-field norms on moving tubes

Source: the spatial norms in Lemma 3.2, PDF page 24. On the physical
interval each coefficient is the genuine maximum of the norm of the
indicated real derivative, over
all labels and all offsets in a fixed closed ball. The material velocity
is the actual point velocity, held constant in the spatial derivative.
The center paths need only be AC; the original field is smooth on the
provided open neighborhood of their closed tubes. Primary compact-maximum
continuity proves coefficient continuity, measurability and integrability.

No coefficient or rotation budget, concentration or transport law is
inferred here. A supplied source open-ball norm may be compared with these
closed-ball maxima separately; every displayed pointwise bound uses the
actual closed ball in the definitions.
-/

noncomputable section
namespace EulerLean.Patch.SourceExteriorNormRegularity

open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι]

/-- Supremum of actual norm values. Compact regularity below proves
finiteness and domination before it is used as a norm maximum. -/
def coefficient {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    (b : ι → ℝ → Plane) (F : ι → ℝ → Plane → E) (t : ℝ) : ℝ :=
  (Finset.univ.sup (fun i => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
    ‖F i t (b i t + z)‖₊))) : ℝ≥0)

def spatialNorm (r : ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  coefficient r b (fun _ t x => spatialJacobian (Function.uncurry V) (t, x))

def hessianNorm (r : ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  coefficient r b (fun _ t x => spatialHessian (Function.uncurry V) (t, x))

def materialNorm [DecidableEq ι] (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) : ℝ → ℝ :=
  coefficient r b (fun i t x => materialJacobian (Function.uncurry V)
    (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x))

theorem coefficient_nonneg {E : Type*} [NormedAddCommGroup E] (r : ℝ)
    (b : ι → ℝ → Plane) (F : ι → ℝ → Plane → E) (t : ℝ) :
    0 ≤ coefficient r b F t := NNReal.coe_nonneg _

/-- Primary compact-maximum continuity, with no maximum-continuity
assumption on the coefficient itself. -/
theorem continuousOn_coefficient {E : Type*} [NormedAddCommGroup E]
    {r T : ℝ} {b : ι → ℝ → Plane} {F : ι → ℝ → Plane → E}
    (hF : ∀ i, Continuous (fun p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      F i p.1 (b i p.1 + p.2))) :
    ContinuousOn (coefficient r b F) (Icc (0 : ℝ) T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun t : Icc (0 : ℝ) T =>
      (Finset.univ.sup (fun i => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
        ‖F i t (b i t + z)‖₊))) : ℝ≥0)) := by
    apply Continuous.finset_sup_apply
    intro i _
    simpa only [image_univ] using
      (isCompact_univ : IsCompact (Set.univ : Set (Metric.closedBall (0 : Plane) r))).continuous_sSup
        (hF i).nnnorm
  exact NNReal.continuous_coe.comp hc

theorem norm_le_coefficient {E : Type*} [NormedAddCommGroup E]
    {r t : ℝ} {b : ι → ℝ → Plane} {F : ι → ℝ → Plane → E}
    (hF : ∀ i, Continuous (fun z : Metric.closedBall (0 : Plane) r =>
      F i t (b i t + z))) (i : ι) {z : Plane} (hz : z ∈ Metric.closedBall (0 : Plane) r) :
    ‖F i t (b i t + z)‖ ≤ coefficient r b F t := by
  have hbdd : BddAbove (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
      ‖F i t (b i t + z)‖₊)) :=
    by simpa only [image_univ] using (isCompact_univ.image (hF i).nnnorm).bddAbove
  exact NNReal.coe_le_coe.mpr ((le_csSup hbdd (mem_range_self (⟨z, hz⟩ : Metric.closedBall (0 : Plane) r))).trans
    (Finset.le_sup (f := fun j => sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r =>
      ‖F j t (b j t + z)‖₊))) (Finset.mem_univ i)))

/-- Actual spatial restriction of the full derivative at a single point. -/
theorem spatialJacobian_eq_at {V : (ℝ × Plane) → Plane} {p : ℝ × Plane}
    (hV : DifferentiableAt ℝ V p) :
    spatialJacobian V p = restrictVector (fderiv ℝ V p) :=
  (hV.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

theorem contDiffOn_spatialJacobian {V : (ℝ × Plane) → Plane} {S : Set (ℝ × Plane)}
    (hS : IsOpen S) (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (spatialJacobian V) S := by
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hV
  exact (restrictVector.contDiff.comp_contDiffOn hD.2).congr (fun p hp =>
    spatialJacobian_eq_at ((hV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)))

theorem continuousOn_spatialHessian {V : (ℝ × Plane) → Plane} {S : Set (ℝ × Plane)}
    (hS : IsOpen S) (hV : ContDiffOn ℝ (⊤ : ℕ∞) V S) :
    ContinuousOn (spatialHessian V) S := by
  have hJ := contDiffOn_spatialJacobian hS hV
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hC : ContinuousOn (fun p => (fderiv ℝ (spatialJacobian V) p).comp
      AdaptedTimeDerivative.spatialInjection) S :=
    hD.2.continuousOn.clm_comp continuousOn_const
  apply hC.congr
  intro p hp
  have hd : HasFDerivAt (spatialJacobian V) (fderiv ℝ (spatialJacobian V) p) p :=
    ((hJ.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun x : Plane => (p.1, x)) AdaptedTimeDerivative.spatialInjection p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hd.comp p.2 hi).fderiv

variable [DecidableEq ι]

/-- Genuine smoothness on an open neighborhood of the actual closed
tubes gives continuous actual spatial, material and Hessian norms.
There is no temporal differentiability requirement on the AC centers. -/
theorem source_norms_continuous {r T ell : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) r → (t, x) ∈ S) :
    ContinuousOn (spatialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (materialNorm r ε b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (hessianNorm r b V) (Icc (0 : ℝ) T) := by
  have hbc (i : ι) : Continuous (fun t : Icc (0 : ℝ) T => b i t) :=
    continuousOn_iff_continuous_domRestrict.mp (by simpa only [uIcc_of_le hT] using (hb i).continuousOn)
  have hp (i : ι) : Continuous (fun p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      ((p.1 : ℝ), b i p.1 + p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (((hbc i).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hmap (i : ι) (p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r) :
      ((p.1 : ℝ), b i p.1 + p.2) ∈ S := by
    apply hTube p.1 p.1.property i
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using p.2.property
  have hJ := contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hH := continuousOn_spatialHessian hS hV
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (t, b i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self hr)
  have hpoint (i : ι) : Continuous (fun t : Icc (0 : ℝ) T =>
      PrescribedExteriorTransport.sourcePointVelocity ε b V t i) :=
    continuousOn_iff_continuous_domRestrict.mp
      (SourceMeanCenter.continuousOn_sourcePointVelocity ε hT hell hb hsep hS hV hgraph i)
  refine ⟨continuousOn_coefficient (fun i => hJ.continuousOn.comp_continuous (hp i) (hmap i)),
    continuousOn_coefficient (fun i => ?_),
    continuousOn_coefficient (fun i => hH.comp_continuous (hp i) (hmap i))⟩
  exact (hDJ.2.continuousOn.comp_continuous (hp i) (hmap i)).clm_apply
    (continuous_const.prodMk ((hpoint i).comp continuous_fst))

theorem source_norms_nonneg (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane)
    (V : ℝ → Plane → Plane) (t : ℝ) :
    0 ≤ spatialNorm r b V t ∧ 0 ≤ materialNorm r ε b V t ∧ 0 ≤ hessianNorm r b V t :=
  ⟨coefficient_nonneg _ _ _ _, coefficient_nonneg _ _ _ _, coefficient_nonneg _ _ _ _⟩

/-- The displayed coefficients dominate the ACTUAL derivatives at every
point of every physical closed ball. Compactness proves finiteness before
the supremum estimate; there is no assigned norm-bound hypothesis. -/
theorem source_norms_bound {r t : ℝ} (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ i x, x ∈ Metric.closedBall (b i t) r → (t, x) ∈ S)
    (i : ι) {x : Plane} (hx : x ∈ Metric.closedBall (b i t) r) :
    ‖spatialJacobian (Function.uncurry V) (t, x)‖ ≤ spatialNorm r b V t ∧
      ‖materialJacobian (Function.uncurry V)
        (PrescribedExteriorTransport.sourcePointVelocity ε b V t i) (t, x)‖ ≤ materialNorm r ε b V t ∧
      ‖spatialHessian (Function.uncurry V) (t, x)‖ ≤ hessianNorm r b V t := by
  have hp (j : ι) : Continuous (fun z : Metric.closedBall (0 : Plane) r => (t, b j t + z)) := by fun_prop
  have hmap (j : ι) (z : Metric.closedBall (0 : Plane) r) : (t, b j t + z) ∈ S := by
    apply hTube j
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using z.property
  have hJ := contDiffOn_spatialJacobian hS hV
  have hDJ := (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hJ
  have hH := continuousOn_spatialHessian hS hV
  have hA (j : ι) := hJ.continuousOn.comp_continuous (hp j) (hmap j)
  have hB (j : ι) := (hDJ.2.continuousOn.comp_continuous (hp j) (hmap j)).clm_apply
    (continuous_const : Continuous (fun _ : Metric.closedBall (0 : Plane) r =>
      ((1 : ℝ), PrescribedExteriorTransport.sourcePointVelocity ε b V t j)))
  have hC (j : ι) := hH.comp_continuous (hp j) (hmap j)
  have hz : x - b i t ∈ Metric.closedBall (0 : Plane) r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx
  have heq : b i t + (x - b i t) = x := by abel
  have hAb := norm_le_coefficient (b := b) (t := t)
    (F := fun _ s z => spatialJacobian (Function.uncurry V) (s, z)) hA i hz
  have hBb := norm_le_coefficient (b := b) (t := t)
    (F := fun j s z => materialJacobian (Function.uncurry V)
      (PrescribedExteriorTransport.sourcePointVelocity ε b V s j) (s, z)) hB i hz
  have hCb := norm_le_coefficient (b := b) (t := t)
    (F := fun _ s z => spatialHessian (Function.uncurry V) (s, z)) hC i hz
  exact ⟨by simpa only [heq, spatialNorm] using hAb,
    by simpa only [heq, materialNorm] using hBb, by simpa only [heq, hessianNorm] using hCb⟩

/-- Actual compact-norm continuity gives the genuine measured coefficient
paths needed by the source cost calculus. Their integrated budget remains
a separate source hypothesis. -/
theorem source_norms_measurable_and_integrable {r T ell : ℝ}
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hell : 0 < ell)
    (ε : ι → ℝ) {b : ι → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) r → (t, x) ∈ S) :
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

end EulerLean.Patch.SourceExteriorNormRegularity
