import EulerLean.Euler.RoughRelativeWork
import EulerLean.Euler.RelativeConservativeCurl
import EulerLean.Euler.CanonicalTrajectory
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Euler.NeutralCanonicalL2
import EulerLean.Euler.CanonicalHolderModulus

/-!
# Actual canonical relative spatial work with a compact exterior stream

Source PDF86–87, the rough integration-by-parts step for two bounded compact
patches with equal circulation. Genuine L1/top vorticity gives all finite
source memberships and the actual canonical weak Jacobians. Neutrality and
the actual essential compact carrier derive global L2 of ONLY the relative
velocity. Actual canonical divergence/curl tests, true uniform continuity,
and finite pointwise speed derive EVERY hypothesis of RoughRelativeWork.
No differential or smoothing certificate is a final canonical input.

For the actual compact exterior stream P, put sigma=omega1+Delta P/(2*pi).
The genuine singular Green theorem identifies canonical(sigma) with the
ORIGINAL canonical(omega1)+J grad P at every point, while the difference
source identifies the ORIGINAL relative velocity. The physical gradient
operator is linear and calibrated on the actual smooth compact exterior
vorticity. Thus its Jacobian is AE exactly J(omega1)+D(J grad P); the final
work formula explicitly uses those SAME two derivative fields.

All work integrals are genuinely L1 before the physical identity is used.
The cutoff exterior curl is retained, never assumed globally zero. No
individual global L2 self-velocity, assigned relative PDE/energy law,
quantitative work bound or uniqueness conclusion is assumed. The auxiliary
sigma route alone gives fixed-extension uniqueness constants; uniform
source estimates must use the separately exposed ORIGINAL Jacobian split.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalRelativeWork
open Set Filter MeasureTheory RieszGradientL2 CanonicalWeakGradient
open scoped Topology ENNReal

theorem memLp_two {f : Plane → ℝ} (h1 : MemLp f 1 volume) (hT : MemLp f ⊤ volume) :
    MemLp f 2 volume := by
  simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hT (by norm_num : (1:ℝ)≤2)

theorem canonical_work {c σ : Plane → ℝ}
    (hc1 : MemLp c 1 volume) (hcT : MemLp c ⊤ volume)
    (hσ1 : MemLp σ 1 volume) (hσT : MemLp σ ⊤ volume)
    (hzero : (∫x,c x)=0) {R : ℝ}
    (hs : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → c x=0) :
    let hσ2 := memLp_two hσ1 hσT
    let J := (applyFunction hσ2 : Plane → Plane →L[ℝ] Plane)
    let a := canonicalVelocity σ
    let w := canonicalVelocity c
    Integrable (fun x=>c x*inner ℝ (perp (w x)) (a x)) volume ∧
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
    (2*Real.pi)*(∫x,c x*inner ℝ (perp (w x)) (a x))=
      -(∫x,inner ℝ (w x) (J x (w x))) := by
  have hc3 := Flow.RegularFlowStrongTransport.memLp_of_one_top hc1 hcT (by norm_num : (1:ℝ)≤3)
  have hσ3 := Flow.RegularFlowStrongTransport.memLp_of_one_top hσ1 hσT (by norm_num : (1:ℝ)≤3)
  have hc2 := memLp_two hc1 hcT
  let hσ2 := memLp_two hσ1 hσT
  have hw2 := NeutralCanonicalL2.memLp_two_canonicalVelocity (by norm_num : (2:ℝ)<3) hc1 hc3 hzero hs
  have hca : ∀ᵐx∂volume,Integrable (fun y=>σ y • kernel (x-y)) volume ∧
      canonicalVelocity σ x=∫y,σ y • kernel (x-y) :=
    Eventually.of_forall (fun x=>⟨integrable_vorticity_smul_kernel_of_memLp_one_top hσ1 hσT x,rfl⟩)
  have hcw : ∀ᵐx∂volume,Integrable (fun y=>c y • kernel (x-y)) volume ∧
      canonicalVelocity c x=∫y,c y • kernel (x-y) :=
    Eventually.of_forall (fun x=>⟨integrable_vorticity_smul_kernel_of_memLp_one_top hc1 hcT x,rfl⟩)
  apply RoughRelativeWork.curl_work
    (CanonicalHolderModulus.uniformContinuous_canonicalVelocity (by norm_num : (2:ℝ)<3) hσ1 hσ3)
    (CanonicalHolderModulus.uniformContinuous_canonicalVelocity (by norm_num : (2:ℝ)<3) hc1 hc3)
    hw2 hc2 (Lp.memLp (applyFunction hσ2)) (Lp.memLp (applyFunction hc2))
    (canonical_weak_jacobian (by norm_num : (2:ℝ)<3) hσ1 hσ3)
    (canonical_weak_jacobian (by norm_num : (2:ℝ)<3) hc1 hc3)
    (norm_canonicalVelocity_le_uniform_one_top hσ1 hσT le_rfl)
    (norm_canonicalVelocity_le_uniform_one_top hc1 hcT le_rfl)
    (fun ψ hψ hcψ=>canonical_spatial_distributionally_divergenceFree hσ1 hca hψ hcψ)
    (fun ψ hψ hcψ=>canonical_spatial_distributionally_divergenceFree hc1 hcw hψ hcψ)
    (fun ψ hψ hcψ=>canonical_spatial_distributional_curl hc1 hcw hψ hcψ)

theorem source_work {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hmass : (∫x,ω₁ x)=∫x,ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₁ x=0)
    (hs₂ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₂ x=0)
    {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    let hσ2 := memLp_two
        (h₁1.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1))
        (h₁T.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤))
    let J := (applyFunction hσ2 : Plane → Plane →L[ℝ] Plane)
    let a := fun x=>canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x
    let w := fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x
    Integrable (fun x=>(ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (a x)) volume ∧
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
    (2*Real.pi)*(∫x,(ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (a x))=
      -(∫x,inner ℝ (w x) (J x (w x))) := by
  have hz : (∫x,(ω₁-ω₂) x)=0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (memLp_one_iff_integrable.mp h₁1) (memLp_one_iff_integrable.mp h₂1),hmass,sub_self]
  have hs : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → (ω₁-ω₂) x=0 := by
    filter_upwards [hs₁,hs₂] with x hx hy
    intro hout
    simp only [Pi.sub_apply,hx hout,hy hout,sub_self]
  have hh := canonical_work (h₁1.sub h₂1) (h₁T.sub h₂T)
    (h₁1.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1))
    (h₁T.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤)) hz hs
  have ha : canonicalVelocity (ω₁+CompactStreamCanonicalRecovery.vorticity P)=
      (fun x=>canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x) :=
    funext (RelativeConservativeCurl.canonical_add_exterior h₁1 h₁T hP hcP)
  have hw : canonicalVelocity (ω₁-ω₂)=(fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) :=
    funext (fun x=>canonicalVelocity_sub (by norm_num : (2:ℝ)<3) h₁1
      (Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T (by norm_num : (1:ℝ)≤3)) h₂1
      (Flow.RegularFlowStrongTransport.memLp_of_one_top h₂1 h₂T (by norm_num : (1:ℝ)≤3)) x)
  simpa only [ha,hw,Pi.sub_apply] using hh

theorem gradient_add_exterior_ae {ω : Plane → ℝ} (h1 : MemLp ω 1 volume) (hT : MemLp ω ⊤ volume)
    {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    let hω2 := memLp_two h1 hT
    let hσ2 := memLp_two (h1.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1))
      (hT.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤))
    (applyFunction hσ2 : Plane → Plane →L[ℝ] Plane)=ᵐ[volume]
      (fun x=>applyFunction hω2 x+fderiv ℝ (ConvectionIntegration.streamTest P) x) := by
  let ρ := CompactStreamCanonicalRecovery.vorticity P
  let hω2 := memLp_two h1 hT
  let hρ2 : MemLp ρ 2 volume := CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 2
  let hσ2 := memLp_two (h1.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP 1))
    (hT.add (CompactStreamCanonicalRecovery.memLp_vorticity hP hcP ⊤))
  have he : applyFunction hσ2=applyFunction hω2+applyFunction hρ2 := by
    exact operator.map_add (hω2.toLp ω) (hρ2.toLp ρ)
  change (applyFunction hσ2 : Plane → Plane →L[ℝ] Plane)=ᵐ[volume] _
  rw [he]
  have hcal := applyFunction_smooth_ae (CompactStreamCanonicalRecovery.contDiff_vorticity hP)
    (CompactStreamCanonicalRecovery.hasCompactSupport_vorticity hcP)
  have hcanon : canonicalVelocity ρ=ConvectionIntegration.streamTest P :=
    funext fun x=>(CompactStreamCanonicalRecovery.canonicalVelocity_vorticity hP hcP x).2
  change (applyFunction hρ2 : Plane → Plane →L[ℝ] Plane)=ᵐ[volume]
    (fderiv ℝ (canonicalVelocity ρ)) at hcal
  rw [hcanon] at hcal
  filter_upwards [Lp.coeFn_add (applyFunction hω2) (applyFunction hρ2),hcal] with x hx hy
  simp only [Pi.add_apply] at hx
  rw [hx,hy]

theorem source_work_original_jacobian {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hmass : (∫x,ω₁ x)=∫x,ω₂ x) {R : ℝ}
    (hs₁ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₁ x=0)
    (hs₂ : ∀ᵐx∂volume,x∉Metric.closedBall (0:Plane) R → ω₂ x=0)
    {P : Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    let hω2 := memLp_two h₁1 h₁T
    let J := fun x=>applyFunction hω2 x+fderiv ℝ (ConvectionIntegration.streamTest P) x
    let a := fun x=>canonicalVelocity ω₁ x+ConvectionIntegration.streamTest P x
    let w := fun x=>canonicalVelocity ω₁ x-canonicalVelocity ω₂ x
    Integrable (fun x=>(ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (a x)) volume ∧
    Integrable (fun x=>inner ℝ (w x) (J x (w x))) volume ∧
    (2*Real.pi)*(∫x,(ω₁ x-ω₂ x)*inner ℝ (perp (w x)) (a x))=
      -(∫x,inner ℝ (w x) (J x (w x))) := by
  have hh := source_work h₁1 h₁T h₂1 h₂T hmass hs₁ hs₂ hP hcP
  have hJ := gradient_add_exterior_ae h₁1 h₁T hP hcP
  have he := hJ.mono (fun x hx=>congrArg
    (fun L : Plane →L[ℝ] Plane=>inner ℝ (canonicalVelocity ω₁ x-canonicalVelocity ω₂ x)
      (L (canonicalVelocity ω₁ x-canonicalVelocity ω₂ x))) hx)
  refine ⟨hh.1,hh.2.1.congr he,?_⟩
  rw [←integral_congr_ae he]
  exact hh.2.2

end EulerLean.Euler.CanonicalRelativeWork
