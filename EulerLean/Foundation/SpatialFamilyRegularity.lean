import EulerLean.Foundation.PlaneMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Generic spatial-family finite calculus and localization

These reusable calculus proofs are adapted from the reviewed source-local
helpers in Patch/NonselfGradientMixedDerivatives without importing private
names or changing that frozen module. Parameter spaces and normed codomains
are arbitrary. Finite sums and constant scalar multiplication preserve
actual spatial smoothness and joint continuity of every actual spatial
jet. Cylinder restriction and true local neighborhoods transfer these
properties to an arbitrary set. No temporal or mixed derivative is inferred.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.SpatialFamilyRegularity
open Set Filter
open scoped Topology

theorem spatial_sum {A E ι : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set Plane} (hU : IsOpen U)
    (J : Finset ι) (f : ι → A → Plane → E)
    (hF : ∀ j ∈ J, ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (f j a) U)
    (hC : ∀ j ∈ J, ∀ m : ℕ, ContinuousOn (fun p : A × Plane =>
      iteratedFDeriv ℝ m (f j p.1) p.2) (univ ×ˢ U)) :
    (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ j ∈ J, f j a x) U) ∧
      ∀ m : ℕ, ContinuousOn (fun p : A × Plane =>
        iteratedFDeriv ℝ m (fun x => ∑ j ∈ J, f j p.1 x) p.2) (univ ×ˢ U) := by
  refine ⟨fun a => ContDiffOn.sum (fun j hj => hF j hj a),?_⟩
  intro m
  have hh : ContinuousOn (fun p : A × Plane => ∑ j ∈ J,
      iteratedFDeriv ℝ m (f j p.1) p.2) (univ ×ˢ U) :=
    continuousOn_finsetSum _ (fun j hj => hC j hj m)
  apply hh.congr
  intro p hp
  exact iteratedFDeriv_fun_sum_apply (fun j hj => ((hF j hj p.1).contDiffAt (hU.mem_nhds hp.2)).of_le
    (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
theorem spatial_smul {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set Plane} (hU : IsOpen U)
    (c : ℝ) (f : A → Plane → E)
    (hF : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U)
    (hC : ∀ m : ℕ, ContinuousOn (fun p : A × Plane =>
      iteratedFDeriv ℝ m (f p.1) p.2) (univ ×ˢ U)) :
    (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => c • f a x) U) ∧
      ∀ m : ℕ, ContinuousOn (fun p : A × Plane =>
        iteratedFDeriv ℝ m (fun x => c • f p.1 x) p.2) (univ ×ˢ U) := by
  refine ⟨fun a => (hF a).const_smul c,?_⟩
  intro m
  apply ((hC m).const_smul c).congr
  intro p hp
  exact iteratedFDeriv_const_smul_apply (((hF p.1).contDiffAt (hU.mem_nhds hp.2)).of_le
    (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
theorem cylinder_continuous {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {U : Set Plane} {f : ℝ × Plane → E}
    (hC : ContinuousOn (fun p : I × Plane => f (p.1,p.2)) (univ ×ˢ U)) :
    ContinuousOn f (I ×ˢ U) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp hC).comp
    (show Continuous (fun p : I ×ˢ U =>
      (⟨((⟨p.1.1,p.2.1⟩ : I),p.1.2),⟨mem_univ _,p.2.2⟩⟩ : univ ×ˢ U)) from
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
theorem local_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × Plane)} {F : ℝ × Plane → E}
    (hLocal : ∀ p ∈ S, ∃ I U, IsOpen I ∧ IsOpen U ∧ p.1 ∈ I ∧ p.2 ∈ U ∧
      (∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F (t,x)) U) ∧
      ∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
        iteratedFDeriv ℝ m (fun x => F (p.1,x)) p.2) (I ×ˢ U)) :
    (∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F (t,x)) ((Prod.mk t) ⁻¹' S)) ∧
      ∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
        iteratedFDeriv ℝ m (fun x => F (p.1,x)) p.2) S := by
  refine ⟨?_,?_⟩
  · intro t x hx
    obtain ⟨I,U,_,hU,ht,hxU,hSmooth,_⟩ := hLocal (t,x) hx
    exact ((hSmooth t ht).contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt
  · intro m p hp
    obtain ⟨I,U,hI,hU,ht,hx,hSmooth,hC⟩ := hLocal p hp
    exact ((hC m).continuousAt ((hI.prod hU).mem_nhds ⟨ht,hx⟩)).continuousWithinAt
end EulerLean.SpatialFamilyRegularity
