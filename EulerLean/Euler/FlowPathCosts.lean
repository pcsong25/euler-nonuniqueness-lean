import EulerLean.Euler.JointSobolevPointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Genuine measure-preserving path costs for logarithmic flow comparison

Source PDF p.66 needs true joint L1 before Fubini and the scalar AC logarithmic
estimate. On any SFinite time measure, an actual jointly measurable individually
measure-preserving map pulls a global Lq density, q>1, to a finite label ball.
The genuine finite-ball Holder estimate gives volume(ball)^(1-1/q), without
requiring the gradient to be globally L1. Both individual maps give one common
conull set of labels and the actual factor two. Norm finiteness is established
before every toReal comparison.

The actual joint weak-Jacobian wrapper constructs the same measurable nonnegative
dyadic maximal density used by the common-null Sobolev theorem. Its time-L1 norm
and both path costs are derived from a genuine time-L1 Jacobian norm, rather than
supplied as flow or pointwise-estimate assumptions.

For velocity errors only local spacetime L1 on a genuine trajectory ball is
needed. The zero extension is globally L1, actual skew measure preservation pulls
it back, and the actual tube identifies it with the physical path error. No global
error L1 hypothesis is introduced. The displacement-to-tube lemma is an honest
intermediate: an ODE/speed proof must still discharge displacement in applications.
There is no terminal-time factor in the constants. Actual ODEs, their scalar log
integration, rough-flow existence and uniform inverse convergence remain separate.
-/

noncomputable section
namespace EulerLean.Euler.FlowPathCosts
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

def ballFactor (q R : ℝ) : ℝ := (volume (ball (0 : Plane) R)).toReal ^ (1 - 1 / q)

/-- Actual finite-ball Holder bound with genuine L1 established first. -/
theorem integral_norm_ball_le {q : ℝ} (hq : 1 < q) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (R : ℝ) :
    IntegrableOn f (ball (0 : Plane) R) volume ∧
      (∫ x in ball (0 : Plane) R, ‖f x‖) ≤
        ballFactor q R * (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1q : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hi : IntegrableOn f (ball (0 : Plane) R) volume :=
    (hf.restrict _).integrable h1q
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1q
    (hf.restrict (ball (0 : Plane) R)).aestronglyMeasurable
  simp only [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal hq0.le,
    Measure.restrict_apply_univ] at hb
  have hraw : eLpNorm f 1 (volume.restrict (ball (0 : Plane) R)) ≤
      eLpNorm f (ENNReal.ofReal q) volume * (volume (ball (0 : Plane) R)) ^ (1 - 1 / q) := by
    apply hb.trans
    gcongr
    exact Measure.restrict_le_self
  have hexp : 0 ≤ 1 - 1 / q := by
    exact sub_nonneg.mpr ((div_le_one hq0).mpr hq.le)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hexp measure_ball_ne_top).ne) hraw
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  simpa only [ballFactor, mul_comm] using ht

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]

omit [SFinite μ] in
/-- Actual joint measurability gives a measurable finite-exponent norm function in time. -/
theorem aestronglyMeasurable_norm_time {G : A → Plane → ℝ} {q : ℝ} (hq : 1 < q)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume)) :
    AEStronglyMeasurable (fun t ↦ (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal) μ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hqz : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hi := (hG.enorm.pow_const q).lintegral_prod_right'
  have hn := (hi.pow_const (1 / q)).ennreal_toReal.aestronglyMeasurable
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal hqz ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le, Function.uncurry] using hn

omit [SFinite μ] in
/-- A genuine integrable norm majorant supplies the actual time L1 norm input. -/
theorem integrable_norm_time_of_bound {G : A → Plane → ℝ} {q : ℝ} (hq : 1 < q)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume))
    (_hqG : ∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume)
    {H : A → ℝ} (hH : Integrable H μ) {C : ℝ}
    (hbound : ∀ᵐ t ∂μ, (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ≤ C * H t) :
    Integrable (fun t ↦ (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal) μ := by
  apply (hH.const_mul C).mono' (aestronglyMeasurable_norm_time hq hG)
  filter_upwards [hbound] with t ht
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using ht

/-- Actual joint path cost L1 and the source Holder bound, with ONE conull set of labels
for temporal cost integrability. The density is only globally Lq, not L1. -/
theorem integrable_path_cost {G : A → Plane → ℝ} {X : A → Plane → Plane}
    {q : ℝ} (hq : 1 < q)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume))
    (hXm : Measurable (Function.uncurry X))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hqG : ∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t ↦ (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal) μ) (R : ℝ) :
    Integrable (fun p : A × Plane ↦ G p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) ∧
      (∀ᵐ a ∂volume.restrict (ball (0 : Plane) R), Integrable (fun t ↦ G t (X t a)) μ) ∧
      (∫ t, (∫ a in ball (0 : Plane) R, ‖G t (X t a)‖) ∂μ) ≤
        ballFactor q R * ∫ t, (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ∂μ := by
  have hskew : MeasurePreserving (fun p : A × Plane ↦ (p.1, X p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hXm (hX.mono fun _ ht ↦ ht.map_eq)
  have hm : AEStronglyMeasurable (fun p : A × Plane ↦ G p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) :=
    (hG.comp_measurePreserving hskew).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hsections : ∀ᵐ t ∂μ,
      IntegrableOn (fun a ↦ G t (X t a)) (ball (0 : Plane) R) volume ∧
        (∫ a in ball (0 : Plane) R, ‖G t (X t a)‖) ≤
          ballFactor q R * (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal := by
    filter_upwards [hX, hqG] with t htX htG
    have hf := htG.comp_measurePreserving htX
    have hi := integral_norm_ball_le hq hf R
    rw [eLpNorm_comp_measurePreserving htG.aestronglyMeasurable htX] at hi
    exact hi
  have hinner : Integrable (fun t ↦ ∫ a in ball (0 : Plane) R, ‖G t (X t a)‖) μ := by
    apply (hNI.const_mul (ballFactor q R)).mono' hm.norm.integral_prod_right'
    filter_upwards [hsections] with t ht
    simpa only [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using ht.2
  have hj : Integrable (fun p : A × Plane ↦ G p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) :=
    (integrable_prod_iff hm).mpr ⟨hsections.mono fun _ ht ↦ ht.1, hinner⟩
  refine ⟨hj, hj.prod_left_ae, ?_⟩
  calc
    _ ≤ ∫ t, ballFactor q R * (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ∂μ :=
      integral_mono_ae hinner (hNI.const_mul _) (hsections.mono fun _ ht ↦ ht.2)
    _ = _ := integral_const_mul _ _

/-- The source's TWO individual MP maps have a genuinely joint-L1 sum cost and
one common conull label set, with the actual factor two in the Holder bound. -/
theorem integrable_two_path_cost {G : A → Plane → ℝ} {X Y : A → Plane → Plane}
    {q : ℝ} (hq : 1 < q)
    (hG : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume))
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂μ, MeasurePreserving (Y t) volume volume)
    (hqG : ∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t ↦ (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal) μ) (R : ℝ) :
    Integrable (fun p : A × Plane ↦ G p.1 (X p.1 p.2) + G p.1 (Y p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) ∧
      (∀ᵐ a ∂volume.restrict (ball (0 : Plane) R),
        Integrable (fun t ↦ G t (X t a) + G t (Y t a)) μ) ∧
      (∫ t, (∫ a in ball (0 : Plane) R, ‖G t (X t a) + G t (Y t a)‖) ∂μ) ≤
        2 * ballFactor q R * ∫ t, (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ∂μ := by
  have hx := integrable_path_cost hq hG hXm hX hqG hNI R
  have hy := integrable_path_cost hq hG hYm hY hqG hNI R
  have hj := hx.1.add hy.1
  refine ⟨hj, hj.prod_left_ae, ?_⟩
  have hb : (∫ p : A × Plane, ‖G p.1 (X p.1 p.2) + G p.1 (Y p.1 p.2)‖
      ∂μ.prod (volume.restrict (ball (0 : Plane) R))) ≤
      (∫ p : A × Plane, ‖G p.1 (X p.1 p.2)‖ ∂μ.prod (volume.restrict (ball (0 : Plane) R))) +
        ∫ p : A × Plane, ‖G p.1 (Y p.1 p.2)‖ ∂μ.prod (volume.restrict (ball (0 : Plane) R)) := by
    rw [← integral_add hx.1.norm hy.1.norm]
    exact integral_mono_ae hj.norm (hx.1.norm.add hy.1.norm)
      (Filter.Eventually.of_forall fun _ ↦ norm_add_le _ _)
  have hjn : Integrable (fun p : A × Plane ↦
      ‖G p.1 (X p.1 p.2) + G p.1 (Y p.1 p.2)‖)
      (μ.prod (volume.restrict (ball (0 : Plane) R))) := hj.norm
  rw [integral_prod _ hjn, integral_prod _ hx.1.norm, integral_prod _ hy.1.norm] at hb
  exact hb.trans ((add_le_add hx.2.2 hy.2.2).trans_eq (by ring))

/-- A local spacetime L1 error suffices: the actual joint trajectory tube pulls back its
zero extension. No global drift/error L1 assumption is made. -/
theorem integrable_local_error_path {E : A → Plane → ℝ} {X : A → Plane → Plane}
    (hXm : Measurable (Function.uncurry X))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume) (R S : ℝ)
    (hlocal : Integrable (Function.uncurry E) (μ.prod (volume.restrict (ball (0 : Plane) S))))
    (hTube : ∀ᵐ p ∂μ.prod (volume.restrict (ball (0 : Plane) R)),
      X p.1 p.2 ∈ ball (0 : Plane) S) :
    Integrable (fun p : A × Plane ↦ E p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) ∧
      (∀ᵐ a ∂volume.restrict (ball (0 : Plane) R), Integrable (fun t ↦ E t (X t a)) μ) ∧
      (∫ t, (∫ a in ball (0 : Plane) R, ‖E t (X t a)‖) ∂μ) ≤
        ∫ t, (∫ x in ball (0 : Plane) S, ‖E t x‖) ∂μ := by
  let cut : A × Plane → ℝ := (Set.univ ×ˢ ball (0 : Plane) S).indicator (Function.uncurry E)
  have hs : MeasurableSet (Set.univ ×ˢ ball (0 : Plane) S : Set (A × Plane)) :=
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set A)).prod measurableSet_ball
  have hcut : Integrable cut (μ.prod volume) := by
    apply (integrable_indicator_iff hs).mpr
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hlocal
  have hskew : MeasurePreserving (fun p : A × Plane ↦ (p.1, X p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hXm (hX.mono fun _ ht ↦ ht.map_eq)
  have hcomp := hskew.integrable_comp_of_integrable hcut
  have hrestrict := hcomp.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self : volume.restrict (ball (0 : Plane) R) ≤ volume))
  have heq : (fun p : A × Plane ↦ cut (p.1, X p.1 p.2)) =ᵐ[
      μ.prod (volume.restrict (ball (0 : Plane) R))] (fun p ↦ E p.1 (X p.1 p.2)) := by
    filter_upwards [hTube] with p hp
    change (Set.univ ×ˢ ball (0 : Plane) S).indicator (Function.uncurry E)
      (p.1, X p.1 p.2) = _
    exact indicator_of_mem (show (p.1, X p.1 p.2) ∈ Set.univ ×ˢ ball (0 : Plane) S from
      ⟨mem_univ _, hp⟩) _
  have hj : Integrable (fun p : A × Plane ↦ E p.1 (X p.1 p.2))
      (μ.prod (volume.restrict (ball (0 : Plane) R))) := hrestrict.congr heq
  have hraw := eLpNorm_mono_measure (fun p : A × Plane ↦ cut (p.1, X p.1 p.2))
    (p := 1) (Measure.prod_mono (show μ ≤ μ from le_rfl)
      (Measure.restrict_le_self : volume.restrict (ball (0 : Plane) R) ≤ volume))
  have hnorm : eLpNorm (fun p : A × Plane ↦ cut (p.1, X p.1 p.2)) 1 (μ.prod volume) =
      eLpNorm cut 1 (μ.prod volume) := by
    simpa only [Function.comp_def] using
      eLpNorm_comp_measurePreserving (p := 1) hcut.aestronglyMeasurable hskew
  rw [hnorm] at hraw
  have ht := ENNReal.toReal_mono (memLp_one_iff_integrable.mpr hcut).eLpNorm_ne_top hraw
  rw [eLpNorm_congr_ae heq] at ht
  change (eLpNorm (fun p : A × Plane ↦ E p.1 (X p.1 p.2)) 1
      (μ.prod (volume.restrict (ball (0 : Plane) R)))).toReal ≤
    (eLpNorm cut 1 (μ.prod volume)).toReal at ht
  rw [show eLpNorm cut 1 (μ.prod volume) = eLpNorm (Function.uncurry E) 1
      (μ.prod (volume.restrict (ball (0 : Plane) S))) by
    change eLpNorm ((Set.univ ×ˢ ball (0 : Plane) S).indicator (Function.uncurry E)) 1
      (μ.prod volume) = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, ← Measure.prod_restrict,
      Measure.restrict_univ]] at ht
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hj.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hlocal.aestronglyMeasurable] at ht
  refine ⟨hj, hj.prod_left_ae, ?_⟩
  calc
    _ = ∫ p : A × Plane, ‖E p.1 (X p.1 p.2)‖
        ∂μ.prod (volume.restrict (ball (0 : Plane) R)) := (integral_prod _ hj.norm).symm
    _ ≤ ∫ p : A × Plane, ‖Function.uncurry E p‖
        ∂μ.prod (volume.restrict (ball (0 : Plane) S)) := ht
    _ = _ := integral_prod _ hlocal.norm

omit [SFinite μ] in
/-- A genuine displacement bound gives the local-error tube on the actual finite label ball. -/
theorem ae_tube_of_displacement {X : A → Plane → Plane} {R S U : ℝ} (hRS : R + U ≤ S)
    (hdisp : ∀ᵐ p ∂μ.prod volume, ‖X p.1 p.2 - p.2‖ ≤ U) :
    ∀ᵐ p ∂μ.prod (volume.restrict (ball (0 : Plane) R)), X p.1 p.2 ∈ ball (0 : Plane) S := by
  have hd := hdisp.filter_mono (ae_mono (Measure.prod_mono le_rfl
    (Measure.restrict_le_self : volume.restrict (ball (0 : Plane) R) ≤ volume)))
  have hb : ∀ᵐ p ∂μ.prod (volume.restrict (ball (0 : Plane) R)), p.2 ∈ ball (0 : Plane) R :=
    (quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict (ball (0 : Plane) R))).ae
      (ae_restrict_mem measurableSet_ball)
  filter_upwards [hd, hb] with p hdp hbp
  have hn : ‖X p.1 p.2‖ ≤ ‖X p.1 p.2 - p.2‖ + ‖p.2‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X p.1 p.2 - p.2) p.2
  have ha : ‖p.2‖ < R := mem_ball_zero_iff.mp hbp
  exact mem_ball_zero_iff.mpr (by linarith)

/-- The actual jointly measurable maximal density and every Sobolev path-cost premise
are derived from genuine joint weak-Jacobian data and a true time-L1 Jacobian norm.
One conull set of labels works for BOTH temporal integrability and the pointwise bound. -/
theorem exists_joint_sobolev_path_costs {u : A → Plane → Plane}
    {J : A → Plane → Plane →L[ℝ] Plane} {X Y : A → Plane → Plane}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u) (μ.prod volume))
    (hJm : AEStronglyMeasurable (Function.uncurry J) (μ.prod volume))
    (hweak : ∀ᵐ t ∂μ, CanonicalWeakGradient.IsWeakJacobian (u t) (J t))
    (hup : ∀ᵐ t ∂μ, MemLp (u t) p volume)
    (hJq : ∀ᵐ t ∂μ, MemLp (J t) (ENNReal.ofReal q) volume)
    (hJNI : Integrable (fun t ↦ (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal) μ)
    (hXm : Measurable (Function.uncurry X)) (hYm : Measurable (Function.uncurry Y))
    (hX : ∀ᵐ t ∂μ, MeasurePreserving (X t) volume volume)
    (hY : ∀ᵐ t ∂μ, MeasurePreserving (Y t) volume volume) (R : ℝ) :
    ∃ G : A → Plane → ℝ, Measurable (Function.uncurry G) ∧ (∀ t x, 0 ≤ G t x) ∧
      (∀ᵐ t ∂μ, MemLp (G t) (ENNReal.ofReal q) volume) ∧
      Integrable (fun z : A × Plane ↦ G z.1 (X z.1 z.2) + G z.1 (Y z.1 z.2))
        (μ.prod (volume.restrict (ball (0 : Plane) R))) ∧
      (∀ᵐ a ∂volume.restrict (ball (0 : Plane) R),
        Integrable (fun t ↦ G t (X t a) + G t (Y t a)) μ ∧
        ∀ᵐ t ∂μ, ‖u t (X t a) - u t (Y t a)‖ ≤
          32 * ‖X t a - Y t a‖ * (G t (X t a) + G t (Y t a))) ∧
      (∫ a in ball (0 : Plane) R, ∫ t, ‖G t (X t a) + G t (Y t a)‖ ∂μ) ≤
        2 * ballFactor q R * PlaneMaximal.normConstant q *
          ∫ t, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∂μ := by
  obtain ⟨G, hGm, hG0, hGt, hpoint⟩ :=
    JointSobolevPointwise.exists_joint_bound_along_maps hp hq hu hJm hweak hup hJq
      hXm hYm hX hY
  have hGq := hGt.mono fun _ ht ↦ ht.1
  have hNI := integrable_norm_time_of_bound hq hGm.aestronglyMeasurable hGq hJNI
    (hGt.mono fun _ ht ↦ ht.2)
  have hcost := integrable_two_path_cost hq hGm.aestronglyMeasurable
    hXm hYm hX hY hGq hNI R
  refine ⟨G, hGm, hG0, hGq, hcost.1, ?_, ?_⟩
  · have hpR := hpoint.filter_mono (ae_mono
      (Measure.restrict_le_self : volume.restrict (ball (0 : Plane) R) ≤ volume))
    filter_upwards [hcost.2.1, hpR] with a ha hpa
    exact ⟨ha, hpa⟩
  · have hn : (∫ t, (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ∂μ) ≤
        PlaneMaximal.normConstant q *
          ∫ t, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∂μ := by
      calc
        _ ≤ ∫ t, PlaneMaximal.normConstant q *
            (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∂μ :=
          integral_mono_ae hNI (hJNI.const_mul _) (hGt.mono fun _ ht ↦ ht.2)
        _ = _ := integral_const_mul _ _
    have hjn : Integrable (fun z : A × Plane ↦
        ‖G z.1 (X z.1 z.2) + G z.1 (Y z.1 z.2)‖)
        (μ.prod (volume.restrict (ball (0 : Plane) R))) := hcost.1.norm
    calc
      _ = ∫ t, (∫ a in ball (0 : Plane) R,
          ‖G t (X t a) + G t (Y t a)‖) ∂μ := by
        rw [← integral_prod_symm _ hjn, integral_prod _ hjn]
      _ ≤ 2 * ballFactor q R *
          ∫ t, (eLpNorm (G t) (ENNReal.ofReal q) volume).toReal ∂μ := hcost.2.2
      _ ≤ 2 * ballFactor q R * (PlaneMaximal.normConstant q *
          ∫ t, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal ∂μ) :=
        mul_le_mul_of_nonneg_left hn (by dsimp only [ballFactor]; positivity)
      _ = _ := by ring

end EulerLean.Euler.FlowPathCosts
