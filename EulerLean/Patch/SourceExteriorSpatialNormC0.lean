import EulerLean.Patch.SourceExteriorNormIdentification
import EulerLean.Foundation.SpatialJetContinuity

/-!
# Actual closed-time source spatial norms from spatial data

Source PDF p.24: A and H are the original raw L-infinity norms of the
ACTUAL spatial Jacobian and Hessian on the ENTIRE union of receiving
open balls. Actual closed-time joint continuity on spatial neighborhoods
of the closed receivers yields finite compact maxima before toReal.
Fixed-offset compact maxima then prove the literal A/H C0 on Icc(0,T),
and compact time continuity gives genuine L1 of A, H and H squared.

Only each SPATIAL slice is smooth. The spatial domains need be open
only in space, and the actual Jacobian/Hessian need joint C0 only on
the CLOSED physical slab. Genuine first/second derivative witnesses and
closed-ball point caps are derived. No endpoint TIME jet, spacetime
infinity, coefficient regularity/integrability certificate, numerical
source budget or stopped-family producer is assumed or claimed.
The receiving radius is general; use 2*r for the manuscript's N(t).
-/

noncomputable section
namespace EulerLean.Patch.SourceExteriorSpatialNormC0
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped ENNReal NNReal Topology

variable {ι : Type*} [Fintype ι]

private theorem norm_properties {E : Type*} [NormedAddCommGroup E]
    {r T : ℝ} (hr : 0 < r) {b : ι → ℝ → Plane}
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    {F : ℝ × Plane → E} {S : Set (ℝ × Plane)} (hF : ContinuousOn F S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) r → (t,x) ∈ S) :
    let raw := fun t => eLpNorm (fun x => F (t,x)) ⊤
      ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t))
    let c := SourceExteriorNormRegularity.coefficient r b (fun _ t x => F (t,x))
    ContinuousOn (fun t => (raw t).toReal) (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, raw t < ⊤ ∧ raw t = ENNReal.ofReal (c t) ∧
        MemLp (fun x => F (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) ∧
        ∀ i x, x ∈ Metric.closedBall (b i t) r → ‖F (t,x)‖ ≤ (raw t).toReal := by
  let raw := fun t => eLpNorm (fun x => F (t,x)) ⊤
    ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t))
  let c := SourceExteriorNormRegularity.coefficient r b (fun _ t x => F (t,x))
  have hFields (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) :
      ContinuousOn (fun x => F (t,x)) (Metric.closedBall (b i t) r) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (hTube t ht i)
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : raw t = ENNReal.ofReal (c t) := by
    have hh := CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq hr (hFields t ht)
    simp_rw [CompactBallEssentialNorm.closedBallsNorm,CompactBallEssentialNorm.closedBallNorm_eq_offset] at hh
    simpa only [raw,c,SourceExteriorNormIdentification.neighborhood,
      SourceExteriorNormRegularity.coefficient,ENNReal.ofReal_coe_nnreal] using hh
  have hc0 (t : ℝ) : 0 ≤ c t := SourceExteriorNormRegularity.coefficient_nonneg _ _ _ _
  have hReal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (raw t).toReal=c t := by
    rw [hEq t ht,ENNReal.toReal_ofReal (hc0 t)]
  have hOffset (i : ι) : Continuous (fun p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
      F (p.1,b i p.1+p.2)) := by
    have hbc := continuousOn_iff_continuous_domRestrict.mp (hb i)
    have hp : Continuous (fun p : Icc (0 : ℝ) T × Metric.closedBall (0 : Plane) r =>
        ((p.1 : ℝ),b i p.1+p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((hbc.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
    apply hF.comp_continuous hp
    intro p
    apply hTube p.1 p.1.property i
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using p.2.property
  have hc : ContinuousOn c (Icc (0 : ℝ) T) :=
    SourceExteriorNormRegularity.continuousOn_coefficient hOffset
  refine ⟨hc.congr (fun t ht => hReal t ht),?_⟩
  intro t ht
  refine ⟨by change raw t < ⊤; rw [hEq t ht]; exact ENNReal.ofReal_lt_top,hEq t ht,?_,?_⟩
  · have hC := ContinuousOn.iUnion_of_isOpen
      (fun i => (hFields t ht i).mono Metric.ball_subset_closedBall) (fun _ => Metric.isOpen_ball)
    exact ⟨hC.aestronglyMeasurable (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet,
      by change raw t < ⊤; rw [hEq t ht]; exact ENNReal.ofReal_lt_top⟩
  · intro i x hx
    have hz : x-b i t ∈ Metric.closedBall (0 : Plane) r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hx
    have hCo (j : ι) : Continuous (fun z : Metric.closedBall (0 : Plane) r => F (t,b j t+z)) :=
      (hOffset j).comp ((continuous_const : Continuous (fun _ : Metric.closedBall (0 : Plane) r =>
        (⟨t,ht⟩ : Icc (0 : ℝ) T))).prodMk continuous_id)
    have hh := SourceExteriorNormRegularity.norm_le_coefficient
      (F := fun _ s z => F (s,z)) hCo i hz
    rw [hReal t ht]
    simpa only [c,add_sub_cancel] using hh

/-- The literal source A/H are closed C0, with genuine raw norm
identities/finiteness, actual L-infinity membership and spatial jets/caps. -/
theorem properties {r T : ℝ} (hr : 0 < r) {b : ι → ℝ → Plane}
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    {V : ℝ → Plane → Plane} {U : ℝ → Set Plane}
    (hU : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (U t))
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (V t) (U t))
    (hG : ContinuousOn (spatialJacobian (Function.uncurry V)) {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hH : ContinuousOn (spatialHessian (Function.uncurry V)) {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) r → x ∈ U t) :
    ContinuousOn (SourceExteriorNormIdentification.spatialNorm r b V) (Icc (0 : ℝ) T) ∧
      ContinuousOn (SourceExteriorNormIdentification.hessianNorm r b V) (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) < ⊤ ∧
        eLpNorm (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) < ⊤ ∧
        eLpNorm (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) =
          ENNReal.ofReal (SourceExteriorNormRegularity.spatialNorm r b V t) ∧
        eLpNorm (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) =
          ENNReal.ofReal (SourceExteriorNormRegularity.hessianNorm r b V t) ∧
        MemLp (fun x => spatialJacobian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) ∧
        MemLp (fun x => spatialHessian (Function.uncurry V) (t,x)) ⊤
          ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood r b t)) ∧
        ∀ i x, x ∈ Metric.closedBall (b i t) r →
          HasFDerivAt (V t) (spatialJacobian (Function.uncurry V) (t,x)) x ∧
          HasFDerivAt (fun y => spatialJacobian (Function.uncurry V) (t,y))
            (spatialHessian (Function.uncurry V) (t,x)) x ∧
          ‖spatialJacobian (Function.uncurry V) (t,x)‖ ≤ SourceExteriorNormIdentification.spatialNorm r b V t ∧
          ‖spatialHessian (Function.uncurry V) (t,x)‖ ≤ SourceExteriorNormIdentification.hessianNorm r b V t := by
  have hContain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) (x : Plane)
      (hx : x ∈ Metric.closedBall (b i t) r) :
      (t,x) ∈ {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1} := ⟨ht,hTube t ht i x hx⟩
  have hA := norm_properties (E := Plane →L[ℝ] Plane)
    (F := spatialJacobian (Function.uncurry V)) hr hb hG hContain
  have hB := norm_properties (E := Plane →L[ℝ] (Plane →L[ℝ] Plane))
    (F := spatialHessian (Function.uncurry V)) hr hb hH hContain
  refine ⟨hA.1,hB.1,?_⟩
  intro t ht
  have ha := hA.2 t ht
  have hh := hB.2 t ht
  refine ⟨ha.1,hh.1,ha.2.1,hh.2.1,ha.2.2.1,hh.2.2.1,?_⟩
  intro i x hx
  have hxU := hTube t ht i x hx
  have hDx := ((hSlice t ht).contDiffAt ((hU t ht).mem_nhds hxU)).differentiableAt (by simp)
  have hDG := (contDiffOn_infty_iff_fderiv_of_isOpen (hU t ht)).mp (hSlice t ht)
  have hDxx := (hDG.2.contDiffAt ((hU t ht).mem_nhds hxU)).differentiableAt (by simp)
  exact ⟨hDx.hasFDerivAt,hDxx.hasFDerivAt,ha.2.2.2 i x hx,hh.2.2.2 i x hx⟩

/-- Actual closed-time compact-max continuity proves L1 of the
original A, H and H squared, before any numerical budget is used. -/
theorem integrable {r T : ℝ} (hr : 0 < r) {b : ι → ℝ → Plane}
    (hb : ∀ i, ContinuousOn (b i) (Icc (0 : ℝ) T))
    {V : ℝ → Plane → Plane} {U : ℝ → Set Plane}
    (hU : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (U t))
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (V t) (U t))
    (hG : ContinuousOn (spatialJacobian (Function.uncurry V)) {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hH : ContinuousOn (spatialHessian (Function.uncurry V)) {p | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ U p.1})
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (b i t) r → x ∈ U t) :
    Integrable (SourceExteriorNormIdentification.spatialNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (SourceExteriorNormIdentification.hessianNorm r b V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      Integrable (fun t => (SourceExteriorNormIdentification.hessianNorm r b V t)^2)
        ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have h := properties hr hb hU hSlice hG hH hTube
  exact ⟨h.1.integrableOn_compact isCompact_Icc,h.2.1.integrableOn_compact isCompact_Icc,
    (h.2.1.pow 2).integrableOn_compact isCompact_Icc⟩

end EulerLean.Patch.SourceExteriorSpatialNormC0
