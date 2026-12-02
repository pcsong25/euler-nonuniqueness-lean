import EulerLean.Euler.BackwardRegularFlow
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Reflected actual canonical transport

Source PDF pp.30--32, the separate closed-material-endpoint construction
frontier. Reflection stays inside the ORIGINAL interval. Actual current
L1/L3 and both singular kernel rows are derived before canonical sign
reversal. The unsigned tag has its actual endpoint datum; total vorticity
and canonical velocity both change sign. Existing original maps supply
the genuine backward RLF, with no new flow or speed oracle.

This constructs no larger interval, concatenation, endpoint material
Jacobian, joint temporal infinity, or complete Lemma4.2.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.ReflectedCanonicalTransport
open Set Filter MeasureTheory
open scoped ENNReal Topology

def density (H : ℝ) (μ : ℝ → Plane → ℝ) (s : ℝ) (x : Plane) : ℝ := μ (H-s) x

def vorticity (H : ℝ) (Ω : ℝ → Plane → ℝ) (s : ℝ) (x : Plane) : ℝ := -Ω (H-s) x

/-- The actual endpoint tag is pulled back through the ORIGINAL MP inverse.
There is no sign change for an unsigned probability tag. -/
theorem exactTransport {H : ℝ} (hH : 0 ≤ H) {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn H μ μ₀ X) :
    Flow.ExactTransportOn H (density H μ) (μ H) (BackwardRegularFlow.backward X Y H) := by
  have hi := hflow.inverse_at H ⟨hH,le_rfl⟩
  have hEnd : μ H =ᵐ[volume] (fun x => μ₀ (Y H x)) := (hi.transport_iff _ _).mp (htr H ⟨hH,le_rfl⟩)
  intro s hs
  have ht : H-s ∈ Icc (0 : ℝ) H := ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
  filter_upwards [hi.inverse_measurePreserving.quasiMeasurePreserving.ae (htr (H-s) ht),hEnd] with x hx he
  exact hx.trans he.symm

/-- The actual restricted-product reflection transfers joint AE measurability. -/
theorem aestronglyMeasurable {H : ℝ} {μ : ℝ → Plane → ℝ}
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane))) :
    AEStronglyMeasurable (Function.uncurry (density H μ))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)) :=
  hμ.comp_quasiMeasurePreserving (TimeReflectionCosts.measurePreserving_spacetime volume H).quasiMeasurePreserving

/-- Actual initial-data conservation supplies current rows and speed BEFORE
the reflected maps are identified as a canonical RLF. -/
theorem canonical_properties {H : ℝ} (hH : 0 ≤ H)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
    (htr : Flow.ExactTransportOn H Ω Ω₀ X)
    (h1 : MemLp Ω₀ 1 volume) (hTop : MemLp Ω₀ ⊤ volume) :
    (∀ s ∈ Icc (0 : ℝ) H, MemLp (density H Ω s) 1 volume ∧
      MemLp (density H Ω s) 3 volume ∧ MemLp (vorticity H Ω s) 1 volume ∧
      MemLp (vorticity H Ω s) 3 volume ∧ ∀ x : Plane,
        Integrable (fun y => Ω (H-s) y • kernel (x-y)) volume ∧
        Integrable (fun y => vorticity H Ω s y • kernel (x-y)) volume ∧
        canonicalVelocity (vorticity H Ω s) x = -canonicalVelocity (Ω (H-s)) x) ∧
    Flow.IsInvertibleRegularLagrangianFlowOn H (fun s => canonicalVelocity (vorticity H Ω s))
      (BackwardRegularFlow.backward X Y H) (BackwardRegularFlow.inverse X Y H) ∧
    Flow.ExactTransportOn H (vorticity H Ω) (fun x => -Ω H x) (BackwardRegularFlow.backward X Y H) := by
  have hCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr h1 t ht
  have hCurrentTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hTop t ht
  have hRows (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H) :
      MemLp (density H Ω s) 1 volume ∧ MemLp (density H Ω s) 3 volume ∧
      MemLp (vorticity H Ω s) 1 volume ∧ MemLp (vorticity H Ω s) 3 volume ∧ ∀ x : Plane,
        Integrable (fun y => Ω (H-s) y • kernel (x-y)) volume ∧
        Integrable (fun y => vorticity H Ω s y • kernel (x-y)) volume ∧
        canonicalVelocity (vorticity H Ω s) x = -canonicalVelocity (Ω (H-s)) x := by
    have ht : H-s ∈ Icc (0 : ℝ) H := ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
    have hm := (hCurrent (H-s) ht).1
    have hm3 : MemLp (Ω (H-s)) 3 volume := by
      simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top hm (hCurrentTop (H-s) ht).1 (by norm_num : (1 : ℝ) ≤ 3)
    refine ⟨hm,hm3,hm.neg,hm3.neg,?_⟩
    intro x
    have hi := integrable_vorticity_smul_kernel_of_two_lt (by norm_num : (2 : ℝ) < 3) hm (by simpa using hm3) x
    have hn : Integrable (fun y => vorticity H Ω s y • kernel (x-y)) volume := by
      simpa only [vorticity,neg_smul,Pi.neg_apply] using! hi.neg
    refine ⟨hi,hn,?_⟩
    simp only [canonicalVelocity,vorticity,neg_smul,integral_neg]
  let M : ℝ := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ ⊤ volume).toReal
  let U : ℝ := (2*Real.pi+1)*M
  have hU : 0 ≤ U := by dsimp only [U,M]; positivity
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (x : Plane) : ‖canonicalVelocity (Ω t) x‖ ≤ U := by
    apply norm_canonicalVelocity_le_uniform_one_top (hCurrent t ht).1 (hCurrentTop t ht).1 _ x
    rw [(hCurrent t ht).2,(hCurrentTop t ht).2]
  have hspeedAE : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 H)).prod volume),
      ‖canonicalVelocity (Ω p.1) p.2‖ ≤ U := by
    rw [←Measure.restrict_univ (μ := (volume : Measure Plane)),Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact hspeed p.1 hp.1 p.2
  have hb := BackwardRegularFlow.regularFlow hH hU hflow hspeedAE ⟨hH,le_rfl⟩
  refine ⟨hRows,⟨hb.measurable,hb.inverse_at,?_⟩,?_⟩
  · filter_upwards [hb.trajectories] with x hx
    refine ⟨hx.1,hx.2.1,?_⟩
    filter_upwards [hx.2.2,ae_restrict_mem measurableSet_Ioo] with s hs hsm
    rw [((hRows s (Ioo_subset_Icc_self hsm)).2.2.2.2 _).2.2]
    exact hs
  · have ht := exactTransport hH hflow htr
    intro s hs
    filter_upwards [ht s hs] with x hx
    exact congrArg Neg.neg hx

end EulerLean.Euler.ReflectedCanonicalTransport
