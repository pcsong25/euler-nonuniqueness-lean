import EulerLean.Euler.PrescribedPatchWorkIdentity
import EulerLean.Euler.PrescribedPatchRelativeEnergy

/-!
# Actual relative patch energy and the original-gradient rate

Source PDF86–87. Two genuine canonical-plus-exterior RLFs transport the
SAME bounded compact L1 datum. Their actual joint density measurability
and a true smooth compact spacetime exterior stream derive the continuous
relative L2 primitive and its literal projected flux. No relative PDE,
energy equation, derivative, regularity, support, circulation or work
integrability certificate is supplied as a hypothesis.

The actual energy is the squared global L2 norm of ONLY the canonical
self-velocity difference. The actual scalar rate is its original physical
circulation integral. The calibrated positive normalized K-div correction,
its genuine L2 adjoint and the proved rough spatial integration by parts
identify the selected primitive work with this SAME rate at EVERY closed
time. Thus the original energy is AC, the rate is continuous and genuinely
integrable, the physical energy derivative holds at EVERY interior time,
and its exact FTC holds at EVERY closed time including both endpoints.
No unsupported two-sided derivative of the raw outside-slab energy is
asserted.

The selected-time and actual-flow companions expose the rate as exactly
-2 times the genuine spatial integral of inner(w,(Jomega1+DV)[w]). The
ORIGINAL canonical weak Jacobian and actual exterior derivative remain
separate. The cutoff exterior curl is retained throughout the derivation;
no global curl-free exterior or individual global L2 self-velocity is
assumed. Quantitative CZ/Osgood bounds and uniqueness are separate. No
private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchEnergyGradient
open Set Filter MeasureTheory CanonicalDivL2 RieszGradientL2 PrescribedPatchWeakTransport
open scoped Topology ENNReal

def rate (ω₁ ω₂ : ℝ → Plane → ℝ) (P : ℝ×Plane → ℝ) (t : ℝ) : ℝ :=
  (4*Real.pi)*∫x,(ω₁ t x-ω₂ t x)*inner ℝ
    (perp (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))
    (canonicalVelocity (ω₁ t) x+StreamTestDerivatives.streamTest P (t,x))

def energy (ω₁ ω₂ : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  (eLpNorm (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) 2 volume).toReal^2

theorem rate_eq_gradient_at {ω₁ ω₂ : ℝ → Plane → ℝ} {P : ℝ×Plane → ℝ} {t : ℝ}
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    (h₁1 : MemLp (ω₁ t) 1 volume) (h₁T : MemLp (ω₁ t) ⊤ volume)
    (h₂1 : MemLp (ω₂ t) 1 volume) (h₂T : MemLp (ω₂ t) ⊤ volume)
    (hmass : (∫x,ω₁ t x)=∫x,ω₂ t x) {R : ℝ}
    (hs₁ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₁ t x=0)
    (hs₂ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₂ t x=0) :
    let J := fun x=>applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T) x+
      fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x
    let w := fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
      rate ω₁ ω₂ P t=-2*(∫x,inner ℝ (w x) (J x (w x))) := by
  have hh := CanonicalRelativeWork.source_work_original_jacobian h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂
    (contDiff_spatialSlice hP t) (hasCompactSupport_spatialSlice hcP t)
  refine ⟨hh.2.1,?_⟩
  have hh' : (2*Real.pi)*(∫x,(ω₁ t x-ω₂ t x)*inner ℝ
    (perp (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))
    (canonicalVelocity (ω₁ t) x+StreamTestDerivatives.streamTest P (t,x)))=
    -(∫x,inner ℝ (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
      ((applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T) x+
        fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x)
          (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))) := hh.2.2
  dsimp only [rate]
  linear_combination 2*hh'

theorem energy_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ×Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume) :
    AbsolutelyContinuousOnInterval (energy ω₁ ω₂) 0 1 ∧
    ContinuousOn (rate ω₁ ω₂ P) (Icc (0:ℝ) 1) ∧
    IntegrableOn (rate ω₁ ω₂ P) (Icc (0:ℝ) 1) volume ∧
    (∀t∈Ioo (0:ℝ) 1,HasDerivAt (energy ω₁ ω₂) (rate ω₁ ω₂ P t) t) ∧
    ∀t∈Icc (0:ℝ) 1,
      Integrable (fun x=>(ω₁ t x-ω₂ t x)*inner ℝ
        (perp (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))
        (canonicalVelocity (ω₁ t) x+StreamTestDerivatives.streamTest P (t,x))) volume ∧
      IntervalIntegrable (rate ω₁ ω₂ P) volume 0 t ∧
      energy ω₁ ω₂ t=∫s in 0..t,rate ω₁ ω₂ P s := by
  let V := StreamTestDerivatives.streamTest P
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := StreamTestDerivatives.contDiff_streamTest hP
  have hcV : HasCompactSupport V := hcP.of_isClosed_subset (isClosed_tsupport V)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  obtain ⟨hF,hw,hPrim⟩ := PrescribedPatchRelativePrimitive.primitive_of_flows
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hω₁ hω₂ hV hcV
  obtain ⟨_,_,⟨R,hR,hS⟩,hmass⟩ := PrescribedPatchL2Path.relative_strongLp_two
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hV hcV
  have hE (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : energy ω₁ ω₂ t=PrescribedPatchRelativeEnergy.energy hF t := by
    rw [energy,PrescribedPatchRelativeEnergy.energy,←show (hw.memLp t ht).toLp
      (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)=
      PrescribedPatchRelativeEnergy.primitive hF t from hPrim t ht,Lp.norm_toLp]
  have hWork (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Integrable (fun x=>(ω₁ t x-ω₂ t x)*inner ℝ
        (perp (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))
        (canonicalVelocity (ω₁ t) x+StreamTestDerivatives.streamTest P (t,x))) volume ∧
      PrescribedPatchRelativeEnergy.work hF t=rate ω₁ ω₂ P t := by
    have h₁1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
    have h₁T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
    have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
    have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
    have hStat := CanonicalRelativeWork.source_work_original_jacobian
      h₁1 h₁T h₂1 h₂T (hmass t ht) (hS t ht).1 (hS t ht).2
      (contDiff_spatialSlice hP t) (hasCompactSupport_spatialSlice hcP t)
    have hC := PrescribedPatchWorkIdentity.correction_work
      h₁1 h₁T h₂1 h₂T (hmass t ht) (hS t ht).1 (hS t ht).2
      (contDiff_spatialSlice hP t) (hasCompactSupport_spatialSlice hcP t)
    refine ⟨hStat.1,?_⟩
    have hp : (hw.memLp t ht).toLp (fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)=
        PrescribedPatchRelativeEnergy.primitive hF t := hPrim t ht
    rw [PrescribedPatchRelativeEnergy.work,PrescribedPatchRelativeEnergy.rhs,
      PrescribedPatchFlux.rhsClass,projIcc_of_mem zero_le_one ht,←hp]
    change 2*inner ℝ ((hw.memLp t ht).toLp _)
      (-(2*Real.pi) • correction ((hF.memLp t ht).toLp _))=_
    let J := fun x=>applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T) x+
      fderiv ℝ (ConvectionIntegration.streamTest (fun x=>P (t,x))) x
    have hC' : 2*inner ℝ ((hw.memLp t ht).toLp _)
        (-(2*Real.pi) • correction ((hF.memLp t ht).toLp _))=
        -2*(∫x,inner ℝ (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
          (J x (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))) := hC.2
    rw [hC']
    dsimp only [rate]
    have hStat' : (2*Real.pi)*(∫x,(ω₁ t x-ω₂ t x)*inner ℝ
        (perp (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))
        (canonicalVelocity (ω₁ t) x+StreamTestDerivatives.streamTest P (t,x)))=
        -(∫x,inner ℝ (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
          (J x (canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x))) := hStat.2.2
    linear_combination -2*hStat'
  have hRate : ContinuousOn (rate ω₁ ω₂ P) (Icc (0:ℝ) 1) :=
    (PrescribedPatchRelativeEnergy.continuous_work hF).continuousOn.congr (fun t ht=>(hWork t ht).2.symm)
  have hFTC (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      IntervalIntegrable (rate ω₁ ω₂ P) volume 0 t ∧ energy ω₁ ω₂ t=∫s in 0..t,rate ω₁ ω₂ P s := by
    have hm (s : ℝ) (hs : s∈uIcc 0 t) : s∈Icc (0:ℝ) 1 := by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1,hs.2.trans ht.2⟩
    have hh := PrescribedPatchRelativeEnergy.work_integral hF t
    refine ⟨hh.1.congr (fun s hs=>(hWork s (hm s (uIoc_subset_uIcc hs))).2),?_⟩
    exact (hE t ht).trans (hh.2.trans (intervalIntegral.integral_congr fun s hs=>(hWork s (hm s hs)).2))
  have hAC := Patch.IntervalScalarTransport.regularity_of_integral_equation
    (m:=energy ω₁ ω₂) (m₀:=0) zero_le_one hRate.integrableOn_Icc
    (fun t ht=>by simpa only [zero_add] using (hFTC t ht).2)
  refine ⟨hAC.1,hRate,hRate.integrableOn_Icc,?_,fun t ht=>⟨(hWork t ht).1,hFTC t ht⟩⟩
  intro t ht
  have hd := PrescribedPatchRelativeEnergy.hasDerivAt_energy hF t
  have hd' : HasDerivAt (energy ω₁ ω₂) (PrescribedPatchRelativeEnergy.work hF t) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hE s (Ioo_subset_Icc_self hs)
  exact hd'.congr_deriv (hWork t (Ioo_subset_Icc_self ht)).2

theorem gradient_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ×Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν) :
    ∀t∈Icc (0:ℝ) 1,
    ∃h₁1 : MemLp (ω₁ t) 1 volume, ∃h₁T : MemLp (ω₁ t) ⊤ volume,
    let J := fun x=>applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T) x+
      fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x
    let w := fun x=>canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
      rate ω₁ ω₂ P t=-2*(∫x,inner ℝ (w x) (J x (w x))) := by
  let V := StreamTestDerivatives.streamTest P
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := StreamTestDerivatives.contDiff_streamTest hP
  have hcV : HasCompactSupport V := hcP.of_isClosed_subset (isClosed_tsupport V)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  obtain ⟨_,_,⟨R,_,hS⟩,hmass⟩ := PrescribedPatchL2Path.relative_strongLp_two
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hV hcV
  intro t ht
  have h₁1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  exact ⟨h₁1,h₁T,rate_eq_gradient_at hP hcP h₁1 h₁T h₂1 h₂T (hmass t ht) (hS t ht).1 (hS t ht).2⟩

end EulerLean.Euler.PrescribedPatchEnergyGradient
