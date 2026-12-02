import EulerLean.Euler.GlobalTransportCancellation

/-!
# Actual classical relative curl work by global integration by parts

Source PDF pp.86–87, the smooth spatial identity before the rough relative
energy passage. The relative field w and its genuine derivative are in L2;
the advecting field a is bounded and has its genuine derivative in L2.
Both actual C1 fields are divergence free, and w is bounded. The field a
itself is NOT required to be globally in L2.

Actual Holder products prove both cubic derivative integrabilities first.
The polarized flux |inner(a,w)| |w| is dominated by A |w|^2, so the genuine
whole-plane cutoff identity applies even though inner(a,w) need not be L1.
The kinetic transport term has integral zero by the separately proved
finite-flux cancellation. The true physical Lamb identity then gives

  integral curl(w) inner(J w,a) = -integral inner(Da[w],w).

Curl has the physical normalization; no kernel or 2*pi factor is changed.
No desired work identity, compactness of either velocity, rough derivative,
relative PDE, energy law or approximation limit is an input. The rough
smoothing passage remains a separate obligation. No private proof is used.
-/

noncomputable section
namespace EulerLean.Euler.ClassicalRelativeWork
open Set Filter MeasureTheory
open scoped Topology

/-- Every cubic term is genuinely integrable before the actual global identities are combined. -/
theorem curl_work {a w : Plane → Plane}
    (ha : ContDiff ℝ 1 a) (hw : ContDiff ℝ 1 w)
    (hw2 : MemLp w 2 volume) (hDw2 : MemLp (fderiv ℝ w) 2 volume)
    (hDa2 : MemLp (fderiv ℝ a) 2 volume)
    {A W : ℝ} (hA : ∀x, ‖a x‖ ≤ A) (hW : ∀x, ‖w x‖ ≤ W)
    (hdiva : ∀x,LinearMap.trace ℝ Plane (fderiv ℝ a x).toLinearMap=0)
    (hdivw : ∀x,LinearMap.trace ℝ Plane (fderiv ℝ w x).toLinearMap=0) :
    Integrable (fun x => PlanarConvection.curlMap (fderiv ℝ w x) * inner ℝ (perp (w x)) (a x)) volume ∧
    Integrable (fun x => inner ℝ (fderiv ℝ a x (w x)) (w x)) volume ∧
    (∫x,PlanarConvection.curlMap (fderiv ℝ w x) * inner ℝ (perp (w x)) (a x)) =
      -(∫x,inner ℝ (fderiv ℝ a x (w x)) (w x)) := by
  have haT : MemLp a ⊤ volume := memLp_top_of_bound ha.continuous.aestronglyMeasurable A (Eventually.of_forall hA)
  have hwT : MemLp w ⊤ volume := memLp_top_of_bound hw.continuous.aestronglyMeasurable W (Eventually.of_forall hW)
  have hdaw : MemLp (fun x => fderiv ℝ a x (w x)) 2 volume :=
    (ContinuousLinearMap.apply ℝ Plane).memLp_of_bilin 2 hwT hDa2
  have hld : Integrable (fun x => inner ℝ (fderiv ℝ a x (w x)) (w x)) volume :=
    memLp_one_iff_integrable.mp ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).memLp_of_bilin 1 hdaw hw2)
  have hdww : MemLp (fun x => fderiv ℝ w x (w x)) 1 volume :=
    (ContinuousLinearMap.apply ℝ Plane).memLp_of_bilin 1 hw2 hDw2
  have hrd : Integrable (fun x => inner ℝ (a x) (fderiv ℝ w x (w x))) volume :=
    memLp_one_iff_integrable.mp ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).memLp_of_bilin 1 haT hdww)
  have hFlux : Integrable (fun x => ‖inner ℝ (a x) (w x)‖*‖w x‖) volume := by
    have hs := memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable |>.mp hw2
    apply (hs.const_mul A).mono' ((ha.continuous.inner hw.continuous).norm.mul hw.continuous.norm).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖inner ℝ (a x) (w x)‖*‖w x‖‖ ≤ A*‖w x‖^2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (‖a x‖*‖w x‖)*‖w x‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (A*‖w x‖)*‖w x‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hibp := GlobalTransportCancellation.inner_integration_by_parts ha hw hw hFlux hld hrd hdivw
  have hkin := GlobalTransportCancellation.kinetic_integral_eq_zero hw ha hw2 hDw2 hA hdiva
  have he (x : Plane) : PlanarConvection.curlMap (fderiv ℝ w x)*inner ℝ (perp (w x)) (a x) =
      inner ℝ (a x) (fderiv ℝ w x (w x)) - inner ℝ (w x) (fderiv ℝ w x (a x)) := by
    have hl := PlanarConvection.lamb_identity (hw.differentiable (by simp) x).hasFDerivAt
    have hg : inner ℝ (gradient (PlanarConvection.kineticEnergy w) x) (a x) =
        inner ℝ (w x) (fderiv ℝ w x (a x)) := by
      rw [PlanarConvection.gradient_kineticEnergy (hw.differentiable (by simp) x).hasFDerivAt]
      exact (fderiv ℝ w x).adjoint_inner_left _ _
    have hh := congrArg (fun v : Plane => inner ℝ v (a x)) hl
    simp only [inner_add_left,real_inner_smul_left,hg] at hh
    have hs := real_inner_comm (fderiv ℝ w x (w x)) (a x)
    linarith
  have hI : Integrable (fun x => PlanarConvection.curlMap (fderiv ℝ w x)*inner ℝ (perp (w x)) (a x)) volume :=
    (hrd.sub hkin.1).congr (Eventually.of_forall fun x => (he x).symm)
  refine ⟨hI,hld,?_⟩
  simp_rw [he]
  rw [integral_sub hrd hkin.1,hkin.2,sub_zero]
  linarith

end EulerLean.Euler.ClassicalRelativeWork
