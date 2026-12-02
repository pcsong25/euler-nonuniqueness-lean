import EulerLean.Patch.PrescribedPatchC0Regularity
import EulerLean.Euler.PrescribedPatchRelativePrimitive

/-!
# Actual relative-velocity primitive with a closed C0 compact exterior

Two actual canonical-plus-Jgrad_xP flows transport the SAME bounded
compact real datum. CLOSED continuity of the ACTUAL spatial gradient of
P and ONE common compact scalar carrier derive all field/path data.
No time derivative or joint spacetime smoothness of P is assumed.

The original normalized flux F is genuinely a strong L2 path and the
original self-velocity difference is genuinely L2 before any real norm
or class test is used. The unchanged bounded correction gives the true
Bochner-integrable rate -(2*pi)*correction(F). Actual scalar transport
FTC gives its tested curl; both classes have zero tested divergence.
Continuous linear tests commute with the actual integral only AFTER
its integrability is proved. Genuine whole-plane L2 div-curl rigidity
then identifies the SAME relative-velocity class at EVERY closed time.

No primitive, work, energy, circulation, current support, density path,
norm bound, velocity time jet or nonlinear uniqueness is an input. The
exterior may have nonzero curl, and individual self velocities need not
be L2. This is a unit-interval auxiliary result; frozen source contracts
and their prescribed-exterior uniqueness theorems are unchanged.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedPatchC0RelativePrimitive

open Set Filter MeasureTheory Euler PrescribedPatchWeakTransport
open PrescribedPatchRelativePrimitive
open scoped Topology ENNReal

theorem primitive_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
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
      ∀t (ht : t∈Icc (0 : ℝ) 1),
        (hw.memLp t ht).toLp (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)=
          ∫s in 0..t,PrescribedPatchFlux.rhsClass hF (projIcc 0 1 zero_le_one s) := by
  let V := StreamTestDerivatives.streamTest P
  have hF := PrescribedPatchC0Regularity.flux_regularity hK hs hG
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop
  have hw := (PrescribedPatchC0Regularity.relative_strongLp_two hK hs hG
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc).1
  refine ⟨hF,hw,?_⟩
  intro t ht
  have h₁1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  have hGI := PrescribedPatchFlux.intervalIntegrable_rhsClass hF 0 t
  apply class_ext
  · intro ψ hψ hcψ
    rw [←(divTest hψ hcψ).intervalIntegral_comp_comm hGI]
    have hzero (s : ℝ) : divTest hψ hcψ
        (PrescribedPatchFlux.rhsClass hF (projIcc 0 1 zero_le_one s))=0 :=
      (rhs_tests hF _ hψ hcψ).1
    simp_rw [hzero]
    rw [intervalIntegral.integral_zero]
    exact (relative_tests h₁1 h₁T h₂1 h₂T (hw.memLp t ht) hψ hcψ).1
  · intro ψ hψ hcψ
    rw [←(curlTest hψ hcψ).intervalIntegral_comp_comm hGI,
      (relative_tests h₁1 h₁T h₂1 h₂T (hw.memLp t ht) hψ hcψ).2]
    have hm := PrescribedPatchC0Regularity.relative_moment hK hs hG
      hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂ hψ hcψ
    calc
      _ = 2*Real.pi * ∫s in 0..t,∫x,fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s) (fun y => V (s,y)) x) :=
        congrArg (fun a => 2*Real.pi*a) (hm.2 t ht).2
      _ = ∫s in 0..t,2*Real.pi * ∫x,fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s) (fun y => V (s,y)) x) :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hst := uIcc_subset_Icc ⟨le_rfl,zero_le_one⟩ ht hs
        simpa only [projIcc_of_mem zero_le_one hst] using (rhs_tests hF ⟨s,hst⟩ hψ hcψ).2.symm

end EulerLean.Patch.PrescribedPatchC0RelativePrimitive
