import EulerLean.Patch.SourceNormalizationJetsC1

/-!
# Genuine source exterior regularity under the original affine normalization

Source PDF pp.23--24, (3.11): t=tin+tau*s and x=d*y. The COORDINATE map
is smooth; the physical field need be only C1 where a time derivative
is actually used. Actual velocity/Jacobian C1 pulls back to the precise
preimage of that physical domain. The unconditional actual spatial-jet
identities identify the original normalized Jacobian BEFORE congruence.

Closed spatial field/Jacobian/Hessian continuity pulls back on ANY
physical set, including the original closed slab, with no spacetime
openness or endpoint time jet. Every fixed smooth spatial slice remains
smooth on the exact dilation preimage of its original spatial domain.
No moving reference translation/acceleration, temporal field infinity,
assigned jet, norm/budget certificate, transport or Euler existence
claim is introduced. Interval and receiver-containment applications
supply their honest physical-domain inclusions separately.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizationRegularityC1
open Set MaterialStreamHessian SourceNormalizationJetsC1
open scoped Topology

private theorem contDiff_point (tin τ d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (point tin τ d) := by
  unfold point time
  fun_prop

theorem continuous_spatial_data {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    {V : ℝ → Plane → Plane} {C : Set (ℝ × Plane)}
    (hV : ContinuousOn (Function.uncurry V) C)
    (hG : ContinuousOn (spatialJacobian (Function.uncurry V)) C)
    (hH : ContinuousOn (spatialHessian (Function.uncurry V)) C) :
    ContinuousOn (Function.uncurry (velocity tin τ d V)) ((point tin τ d) ⁻¹' C) ∧
      ContinuousOn (spatialJacobian (Function.uncurry (velocity tin τ d V))) ((point tin τ d) ⁻¹' C) ∧
      ContinuousOn (spatialHessian (Function.uncurry (velocity tin τ d V))) ((point tin τ d) ⁻¹' C) := by
  have hp : ContinuousOn (point tin τ d) ((point tin τ d) ⁻¹' C) :=
    (contDiff_point tin τ d).continuous.continuousOn
  have hVn := (hV.comp hp (fun _ hx => hx)).const_smul (τ/d)
  have hGn := (hG.comp hp (fun _ hx => hx)).const_smul τ
  have hHn := (hH.comp hp (fun _ hx => hx)).const_smul (τ*d)
  refine ⟨?_,?_,?_⟩
  · exact hVn
  · apply hGn.congr
    intro p _
    exact spatialJacobian_velocity hd tin τ V p
  · apply hHn.congr
    intro p _
    exact spatialHessian_velocity hd tin τ V p

theorem contDiffOn_velocity_gradient {d : ℝ} (hd : 0 < d) (tin τ : ℝ)
    {V : ℝ → Plane → Plane} {S : Set (ℝ × Plane)}
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) S)
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) S) :
    ContDiffOn ℝ 1 (Function.uncurry (velocity tin τ d V)) ((point tin τ d) ⁻¹' S) ∧
      ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry (velocity tin τ d V))) ((point tin τ d) ⁻¹' S) := by
  have hp : ContDiffOn ℝ 1 (point tin τ d) ((point tin τ d) ⁻¹' S) :=
    ((contDiff_point tin τ d).of_le (by simp)).contDiffOn
  have hVn := (hV.comp hp (fun _ hx => hx)).const_smul (τ/d)
  have hGn := (hG.comp hp (fun _ hx => hx)).const_smul τ
  refine ⟨hVn,?_⟩
  apply hGn.congr
  intro p _
  exact spatialJacobian_velocity hd tin τ V p

theorem spatially_smooth (tin τ d s : ℝ) {V : ℝ → Plane → Plane} {U : Set Plane}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (V (time tin τ s)) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (velocity tin τ d V s) ((fun x : Plane => d • x) ⁻¹' U) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Plane => d • x) ((fun x : Plane => d • x) ⁻¹' U) := by
    fun_prop
  exact (hV.comp hd (fun _ hx => hx)).const_smul (τ/d)

end EulerLean.Patch.SourceNormalizationRegularityC1
