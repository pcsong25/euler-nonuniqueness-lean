import EulerLean.Euler.LocalStreamFunction
import EulerLean.Imported.LeanPDE.CompactParametricRegularity

/-!
# Joint smoothness of the actual radial stream

The scalar stream is the existing center-based radial Bochner integral,
with the physical time retained as a genuine parameter. Compact-parameter
integration proves every finite order, and hence real C∞ joint regularity.
The compact subtype measure is related to the actual interval integral by
its measure-preserving inclusion; genuine parameter integrability is proved.

For actual trace-zero spatial derivatives the existing Poincaré identity
gives the spatial derivative and recovers the velocity, at every point
including the center. Compact support of a normalized primitive is separate.
-/

noncomputable section

namespace EulerLean.Euler.ParametricStreamFunction

open Set Filter MeasureTheory LocalStreamFunction
open scoped Topology

abbrev SpaceTime := ℝ × Plane

def radialIntegrand (V : SpaceTime → Plane) (b : Plane) (p : SpaceTime × ℝ) : ℝ :=
  formMap (V (p.1.1, b + p.2 • (p.1.2 - b))) (p.1.2 - b)

def stream (V : SpaceTime → Plane) (b : Plane) (p : SpaceTime) : ℝ :=
  LocalStreamFunction.stream (fun z => V (p.1, z)) b p.2

@[simp] theorem stream_center (V : SpaceTime → Plane) (b : Plane) (t : ℝ) :
    stream V b (t, b) = 0 := LocalStreamFunction.stream_center _ _

theorem contDiff_radialIntegrand {V : SpaceTime → Plane} {n : ℕ∞}
    (hV : ContDiff ℝ n V) (b : Plane) : ContDiff ℝ n (radialIntegrand V b) := by
  have hp : ContDiff ℝ n (fun p : SpaceTime × ℝ =>
      (p.1.1, b + p.2 • (p.1.2 - b))) := by fun_prop
  exact (formMap.contDiff.comp (hV.comp hp)).clm_apply (by fun_prop)

theorem continuous_radialIntegrand {V : SpaceTime → Plane}
    (hV : Continuous V) (b : Plane) : Continuous (radialIntegrand V b) := by
  have hp : Continuous (fun p : SpaceTime × ℝ =>
      (p.1.1, b + p.2 • (p.1.2 - b))) := by fun_prop
  exact (formMap.continuous.comp (hV.comp hp)).clm_apply (by fun_prop)

theorem radial_intervalIntegrable {V : SpaceTime → Plane} (hV : Continuous V)
    (b : Plane) (p : SpaceTime) :
    IntervalIntegrable (fun s : ℝ => radialIntegrand V b (p, s)) volume 0 1 := by
  exact ((continuous_radialIntegrand hV b).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

theorem radial_comap_integrable {V : SpaceTime → Plane} (hV : Continuous V)
    (b : Plane) (p : SpaceTime) :
    Integrable (fun s : Icc (0 : ℝ) 1 => radialIntegrand V b (p, s))
      (volume.comap Subtype.val) := by
  have hm : MeasurePreserving (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  exact hm.integrable_comp_of_integrable (g := fun s : ℝ => radialIntegrand V b (p, s))
    (((continuous_radialIntegrand hV b).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc)

/-- The compact-parametric integral is the literal radial interval integral.
The source measure is the comap, and its inclusion is measure preserving. -/
theorem integral_comap_eq_stream (V : SpaceTime → Plane) (b : Plane) (p : SpaceTime) :
    (∫ s : Icc (0 : ℝ) 1, radialIntegrand V b (p, s) ∂(volume.comap Subtype.val)) =
      stream V b p := by
  have hm : MeasurePreserving (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Icc (0 : ℝ) 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  calc
    _ = ∫ s : ℝ in Icc (0 : ℝ) 1, radialIntegrand V b (p, s) :=
      hm.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Icc)
        (fun s : ℝ => radialIntegrand V b (p, s))
    _ = stream V b p := by
      unfold stream LocalStreamFunction.stream
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
      rfl

theorem contDiff_stream_nat {V : SpaceTime → Plane} {k : ℕ}
    (hV : ContDiff ℝ k V) (b : Plane) : ContDiff ℝ k (stream V b) := by
  have hi := PDE.contDiff_integral_compact_parametrization
    (μ := volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (η := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (contDiff_radialIntegrand hV b) continuous_subtype_val
  have heq : (fun p : SpaceTime =>
      ∫ s : Icc (0 : ℝ) 1, radialIntegrand V b (p, s) ∂(volume.comap Subtype.val)) =
      stream V b := funext (integral_comap_eq_stream V b)
  exact heq ▸ hi

/-- Actual joint real C∞ regularity, proved by all finite orders. No
regularity or time-derivative property of the stream is an input. -/
theorem contDiff_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (stream V b) := by
  apply contDiff_infty.mpr
  intro k
  exact contDiff_stream_nat (hV.of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))) b

theorem contDiff_spatial_slice {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => V (t, x)) :=
  hV.comp (contDiff_const.prodMk contDiff_id)

/-- The spatial derivative is derived from the actual radial primitive on
a positive ball containing the queried point; the center is also covered. -/
theorem hasFDerivAt_spatial_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    (t : ℝ) (x : Plane) :
    HasFDerivAt (fun z => stream V b (t, z)) (formMap (V (t, x))) x := by
  change HasFDerivAt (LocalStreamFunction.stream (fun z : Plane => V (t, z)) b)
    (formMap (V (t, x))) x
  let r := dist x b + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : x ∈ Metric.ball b r := by rw [Metric.mem_ball]; dsimp [r]; linarith
  have hd (z : Plane) (_hz : z ∈ Metric.ball b r) :
      HasFDerivAt (fun w => V (t, w)) (fderiv ℝ (fun w => V (t, w)) z) z :=
    ((contDiff_spatial_slice hV t).differentiable (by simp) z).hasFDerivAt
  exact LocalStreamFunction.hasFDerivAt_stream
    (V := fun z : Plane => V (t, z))
    (DV := fun z : Plane => fderiv ℝ (fun w : Plane => V (t, w)) z)
    (b := b) (x := x) (r := r) hr hd (fun z _ => hdiv t z) hx

theorem gradient_spatial_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    (t : ℝ) (x : Plane) :
    gradient (fun z => stream V b (t, z)) x = -perp (V (t, x)) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_spatial_stream hV b hdiv t x)).gradient

theorem perp_gradient_spatial_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    (t : ℝ) (x : Plane) :
    perp (gradient (fun z => stream V b (t, z)) x) = V (t, x) := by
  rw [gradient_spatial_stream hV b hdiv, perp_neg, perp_perp, neg_neg]

theorem hasFDerivAt_spatial_fderiv_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    (t : ℝ) (x : Plane) :
    HasFDerivAt (fderiv ℝ (fun z => stream V b (t, z)))
      (formMap.comp (fderiv ℝ (fun z => V (t, z)) x)) x := by
  have heq : fderiv ℝ (fun z => stream V b (t, z)) = fun z => formMap (V (t, z)) :=
    funext fun z => (hasFDerivAt_spatial_stream hV b hdiv t z).fderiv
  rw [heq]
  exact formMap.hasFDerivAt.comp x
    (((contDiff_spatial_slice hV t).differentiable (by simp) x).hasFDerivAt)

theorem norm_spatial_hessian_stream {V : SpaceTime → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (b : Plane)
    (hdiv : ∀ t x, LinearMap.trace ℝ Plane (fderiv ℝ (fun z => V (t, z)) x).toLinearMap = 0)
    (t : ℝ) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (fun z => stream V b (t, z))) x‖ =
      ‖fderiv ℝ (fun z => V (t, z)) x‖ := by
  rw [(hasFDerivAt_spatial_fderiv_stream hV b hdiv t x).fderiv, norm_formMap_comp]

end EulerLean.Euler.ParametricStreamFunction
