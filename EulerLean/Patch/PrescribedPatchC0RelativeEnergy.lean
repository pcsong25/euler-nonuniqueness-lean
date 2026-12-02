import EulerLean.Patch.PrescribedPatchC0RelativePrimitive
import EulerLean.Euler.PrescribedPatchRelativeEnergy

/-!
# Actual relative-energy FTC from a closed C0 compact exterior

The actual relative-velocity L2 primitive is DERIVED from the two
original flows and SAME-data transport under closed C0 spatial-gradient
data. The unchanged Bochner FTC and Hilbert norm-square derivative then
give the true work 2<w,-2*pi*correction(F)> and its integral.

The SAME original finite relative norm equals that energy at EVERY
closed time. Its actual raw norm-square path is AC on [0,1], has the
derived derivative at EVERY interior time, and satisfies the exact work
FTC through BOTH endpoints. No work, energy law, derivative, relative
L2, circulation, carrier, speed or time jet is assumed. Individual
canonical self velocities need not be L2; the exterior may have curl.

This is auxiliary unit-interval energy analysis, before the nonlinear
work estimate and Osgood uniqueness. Frozen named contracts and old
uniqueness theorems are unchanged. No endpoint derivative of arbitrary
outside-slab raw representatives or main Euler existence is asserted.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedPatchC0RelativeEnergy

open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open PrescribedPatchRelativeEnergy
open scoped Topology ENNReal

theorem energy_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀t∈Icc (0 : ℝ) 1,∀x∉K,P (t,x)=0)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume) :
    ∃ (hF : StrongLpPath (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t)
          (fun x => StreamTestDerivatives.streamTest P (t,x))) 2 (by norm_num) volume)
      (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume),
      (∀t∈Icc (0 : ℝ) 1,
        (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
          2 volume).toReal^2=energy hF t) ∧
      AbsolutelyContinuousOnInterval (fun s =>
        (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x)
          2 volume).toReal^2) 0 1 ∧
      (∀t∈Ioo (0 : ℝ) 1,HasDerivAt (fun s =>
        (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x)
          2 volume).toReal^2) (work hF t) t) ∧
      ∀t∈Icc (0 : ℝ) 1,IntervalIntegrable (work hF) volume 0 t ∧
        (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
          2 volume).toReal^2=∫s in 0..t,work hF s := by
  obtain ⟨hF,hw,hEq⟩ := PrescribedPatchC0RelativePrimitive.primitive_of_flows
    hK hs hG hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂
  have he (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
      (eLpNorm (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
        2 volume).toReal^2=energy hF t := by
    rw [energy,←show (hw.memLp t ht).toLp
      (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)=primitive hF t
      from hEq t ht,Lp.norm_toLp]
  have hAC := IntervalScalarTransport.regularity_of_integral_equation
    (m := fun s => (eLpNorm (fun x => canonicalVelocity (ω₁ s) x-canonicalVelocity (ω₂ s) x)
      2 volume).toReal^2) (m₀ := 0) zero_le_one
    (continuous_work hF).continuousOn.integrableOn_Icc
    (fun t ht => by simpa only [zero_add] using (he t ht).trans (work_integral hF t).2)
  refine ⟨hF,hw,he,hAC.1,?_,fun t ht =>
    ⟨(work_integral hF t).1,(he t ht).trans (work_integral hF t).2⟩⟩
  intro t ht
  apply (hasDerivAt_energy hF t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he s (Ioo_subset_Icc_self hs)

end EulerLean.Patch.PrescribedPatchC0RelativeEnergy
