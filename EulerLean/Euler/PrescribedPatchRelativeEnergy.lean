import EulerLean.Euler.PrescribedPatchRelativePrimitive
import EulerLean.Patch.IntervalScalarTransport
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual relative-energy FTC before the nonlinear work estimate

Source PDF86–87. The proved actual vector L2 primitive recovers the SAME
relative velocity from G=-(2*pi)*correction(F). Primary Bochner FTC and
the real Hilbert norm-square derivative then give the genuine energy
work 2< w,G >. That work is continuous and integrable BEFORE its FTC.

The final actual-flow theorem proves that the ORIGINAL finite L2 norm
of u_self,1-u_self,2 equals this energy at EVERY closed time. Its actual
norm-square path is AC on [0,1], has the derived derivative at EVERY
interior time, and satisfies the exact energy-work integral at BOTH
endpoints, giving zero initial energy. No velocity-L2, derivative, energy
law, weak PDE, circulation, carrier or work-integrability oracle is an
input. Individual self velocities need not be L2.

This proves the energy FTC, not the source nonlinear-work bound or
Osgood uniqueness. The projected convection cancellation, self-gradient
estimate and exterior-curl work estimate must still be combined for the
uniqueness argument. No endpoint derivative or arbitrary-time-interval
claim is made for the original norm-square representative.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchRelativeEnergy
open Set Filter MeasureTheory CanonicalDivL2 PrescribedPatchWeakTransport
open scoped ENNReal Topology

def rhs {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) : VectorL2 :=
  PrescribedPatchFlux.rhsClass hF (projIcc 0 1 zero_le_one t)

def primitive {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) : VectorL2 :=
  ∫ s in 0..t, rhs hF s

def energy {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) : ℝ :=
  ‖primitive hF t‖^2

def work {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) : ℝ :=
  2*inner ℝ (primitive hF t) (rhs hF t)

theorem continuous_rhs {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume) :
    Continuous (rhs hF) := (PrescribedPatchFlux.continuous_rhsClass hF).comp
      (continuous_projIcc (h:=zero_le_one))

theorem hasDerivAt_primitive {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) :
    HasDerivAt (primitive hF) (rhs hF t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_rhs hF).intervalIntegrable 0 t)
    (continuous_rhs hF).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_rhs hF).continuousAt

theorem continuous_primitive {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) : Continuous (primitive hF) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_primitive hF t).continuousAt)

theorem hasDerivAt_energy {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) :
    HasDerivAt (energy hF) (work hF t) t := (hasDerivAt_primitive hF t).norm_sq

theorem continuous_work {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) : Continuous (work hF) :=
  ((continuous_primitive hF).inner (continuous_rhs hF)).const_mul 2

theorem work_integral {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (t : ℝ) :
    IntervalIntegrable (work hF) volume 0 t ∧ energy hF t = ∫ s in 0..t, work hF s := by
  have hi : IntervalIntegrable (work hF) volume 0 t := (continuous_work hF).intervalIntegrable 0 t
  refine ⟨hi,?_⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_energy hF s) hi
  simpa only [energy,primitive,intervalIntegral.integral_same,norm_zero,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero]
    using hh.symm

theorem energy_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    ∃ (hF : StrongLpPath
        (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)))
        2 (by norm_num) volume)
      (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume),
      (∀ t ∈ Icc (0 : ℝ) 1,
        (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2 = energy hF t) ∧
      AbsolutelyContinuousOnInterval
        (fun s => (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x) 2 volume).toReal^2) 0 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x)
          2 volume).toReal^2) (work hF t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (work hF) volume 0 t ∧
        (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2 =
          ∫ s in 0..t, work hF s := by
  obtain ⟨hF,hw,hEq⟩ := PrescribedPatchRelativePrimitive.primitive_of_flows
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂ hV hcV
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2 = energy hF t := by
    rw [energy,←show (hw.memLp t ht).toLp (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) =
      primitive hF t from hEq t ht,Lp.norm_toLp]
  have hAC := Patch.IntervalScalarTransport.regularity_of_integral_equation
    (m:=fun s => (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x) 2 volume).toReal^2)
    (m₀:=0) zero_le_one (continuous_work hF).continuousOn.integrableOn_Icc
    (fun t ht => by simpa only [zero_add] using (he t ht).trans (work_integral hF t).2)
  refine ⟨hF,hw,he,hAC.1,?_,fun t ht => ⟨(work_integral hF t).1,(he t ht).trans (work_integral hF t).2⟩⟩
  intro t ht
  apply (hasDerivAt_energy hF t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he s (Ioo_subset_Icc_self hs)

end EulerLean.Euler.PrescribedPatchRelativeEnergy
