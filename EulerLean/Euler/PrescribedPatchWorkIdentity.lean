import EulerLean.Euler.CanonicalRelativeWork
import EulerLean.Euler.CanonicalDivAdjoint
import EulerLean.Euler.RelativeCorrectedCurl

/-!
# Actual relative correction work equals the original-gradient work

Source PDF86–87, combining the derived projected relative primitive with
the genuine rough spatial identity. Both original bounded L1 vorticities
have equal mass and actual essential compact carriers. True Holder
products derive the literal normalized transport-flux L2 membership, and
neutral canonical theory derives the actual relative velocity L2 class.
No individual global L2 velocity or flux-membership certificate is input.

The calibrated positive normalized K-div operator has its proved adjoint
on the genuine weak-divergence-free relative velocity. Its L2 pairing is
identified with the actual spatial integral AFTER product integrability.
The literal flux's second term has zero rotated work pointwise. The
already proved rough identity then gives exactly

  2*inner(w,-2*pi*correction(F)) = -2*integral inner(w,(Jomega1+DV)[w]).

The SAME original self-gradient and actual exterior derivative are exposed;
no cutoff-curl norm replaces the source exterior gradient. The exterior
stream may have nonzero curl off the original tube. No desired PDE, energy
ODE, work formula, product-integrability or smoothing oracle is supplied.
This is a static actual-work identification; temporal assembly is separate.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchWorkIdentity
open Set Filter MeasureTheory CanonicalDivL2 RieszGradientL2
open scoped Topology ENNReal

theorem flux_two {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    MemLp (RelativeCorrectedCurl.transportFlux ω₁ ω₂ (ConvectionIntegration.streamTest P)) 2 volume := by
  have hV : MemLp (ConvectionIntegration.streamTest P) ⊤ volume :=
    (ConvectionIntegration.contDiff_streamTest hP).continuous.memLp_of_hasCompactSupport
      (ConvectionIntegration.hasCompactSupport_streamTest hcP)
  have hU₁ := memLp_top_canonicalVelocity_of_memLp_one_top h₁1 h₁T
  have hU₂ := memLp_top_canonicalVelocity_of_memLp_one_top h₂1 h₂T
  have h₁2 := CanonicalRelativeWork.memLp_two h₁1 h₁T
  have h₂2 := CanonicalRelativeWork.memLp_two h₂1 h₂T
  exact ((hU₁.add hV).smul (h₁2.sub h₂2)).add ((hU₁.sub hU₂).smul h₂2)

theorem relative_two {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hmass : (∫x,ω₁ x)=∫x,ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₁ x=0)
    (hs₂ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₂ x=0) :
    MemLp (fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume :=
  RelativePatchCorrectionEnergy.memLp_velocity_difference (by norm_num : (2:ℝ)<3) h₁1
    (Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T (by norm_num : (1:ℝ)≤3)) h₂1
    (Flow.RegularFlowStrongTransport.memLp_of_one_top h₂1 h₂T (by norm_num : (1:ℝ)≤3)) hmass hs₁ hs₂

theorem correction_work {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hmass : (∫x,ω₁ x)=∫x,ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₁ x=0)
    (hs₂ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₂ x=0)
    {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    let w := fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x
    let hw := relative_two h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂
    let F := RelativeCorrectedCurl.transportFlux ω₁ ω₂ (ConvectionIntegration.streamTest P)
    let hF := flux_two h₁1 h₁T h₂1 h₂T hP hcP
    let J := fun x=>applyFunction (CanonicalRelativeWork.memLp_two h₁1 h₁T) x+
      fderiv ℝ (ConvectionIntegration.streamTest P) x
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
    2*inner ℝ (hw.toLp w) (-(2*Real.pi) • correction (hF.toLp F))=
      -2*(∫x,inner ℝ (w x) (J x (w x))) := by
  let w := fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x
  let hw := relative_two h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂
  let F := RelativeCorrectedCurl.transportFlux ω₁ ω₂ (ConvectionIntegration.streamTest P)
  let hF := flux_two h₁1 h₁T h₂1 h₂T hP hcP
  have hs := CanonicalRelativeWork.source_work_original_jacobian h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂ hP hcP
  refine ⟨hs.2.1,?_⟩
  have hadj := CanonicalDivAdjoint.relative_correction_inner h₁1 h₁T h₂1 h₂T hw (hF.toLp F)
  have hAE : (fun x=>inner ℝ (CanonicalDivWeakCurl.rotate (hw.toLp w) x) ((hF.toLp F) x))=ᵐ[volume]
      (fun x=>inner ℝ (perp (w x)) (F x)) := by
    filter_upwards [CanonicalDivWeakCurl.rotate_ae (hw.toLp w),hw.coeFn_toLp,hF.coeFn_toLp] with x hr hx hy
    rw [hr,hx,hy]
  have hI := (L2.integrable_inner (𝕜:=ℝ) (CanonicalDivWeakCurl.rotate (hw.toLp w)) (hF.toLp F)).congr hAE
  have hpoint (x : Plane) : inner ℝ (perp (w x)) (F x)=
      (ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x) := by
    have hz : inner ℝ (perp (w x)) (w x)=0 := by
      simp [Complex.inner,perp_re,perp_im]
      ring
    change inner ℝ (perp (w x)) ((ω₁ x-ω₂ x) •
      (canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x)+ω₂ x • w x)=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,mul_zero,add_zero]
  have hpair : inner ℝ (CanonicalDivWeakCurl.rotate (hw.toLp w)) (hF.toLp F)=
      ∫x,(ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x) := by
    rw [L2.inner_def,integral_congr_ae hAE]
    simp_rw [hpoint]
  change 2*inner ℝ (hw.toLp w) (-(2*Real.pi) • correction (hF.toLp F))=_
  rw [real_inner_smul_right,hadj,hpair]
  linear_combination 2*hs.2.2

end EulerLean.Euler.PrescribedPatchWorkIdentity
