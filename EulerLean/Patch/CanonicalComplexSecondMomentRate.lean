import EulerLean.Patch.KernelMoment
import EulerLean.Patch.ClusterEnergy
import EulerLean.Vortex.ConfigurationField

/-!
# Actual canonical complex second-moment self rate

Source PDF48, the internal Gamma_j^2 term needed for the signed moments
preceding (5.14); compare the original impulse cancellations on PDF33.
The kernel remains exactly K(x)=x-perp/abs(x)^2, with its zero value at0.

Bounded L1 density and an honest AE finite carrier derive the additional
linear-weight singular PRODUCT integrability. True Fubini and the actual
kernel swap then replace the unsymmetrized rate by the integral of
(x-y)*omega(x)*omega(y)*K(x-y). The arbitrary fixed center b cancels
before estimating. Its norm is bounded by abs(omega(x))*abs(omega(y)),
including the diagonal, so the actual internal rate is bounded by the
square of genuine L1 mass, independently of carrier radius and L-infinity
value. No positive density or zero signed mass is needed for this bound.

For the literal four unit-probability tags with strengths Gamma*(+,+,-,-),
the actual signed density has zero mass and L1 mass at most4Gamma before
the same self-rate is bounded by16Gamma^2. Current AE carriers suffice;
no pointwise compact-support representative is silently substituted.

These are fixed-time integral estimates for the ORIGINAL canonical field.
A transported complex moment's time derivative, its remote contribution,
the evolving impulse/signed-moment bounds and the full m=0,1,2 smaller-index
field estimate (5.14) are separate obligations. No desired moment growth,
time jet, field bound, flow or PDE identity is an input or claimed output.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalComplexSecondMomentRate
open Set Filter MeasureTheory Euler KernelMoment
open scoped ENNReal

/-- The literal internal contribution to the derivative of the complex
signed square moment about a fixed arbitrary center. -/
def rateDensity (ω : Plane→ℝ) (b x : Plane) : Plane :=
  (2 : ℝ) • (ω x • ((x-b)*canonicalVelocity ω x))

private def jointDensity (ω : Plane→ℝ) (b : Plane) (p : Plane×Plane) : Plane :=
  (p.1-b)*interactionDensity ω ω p

private theorem integrable_jointDensity {ω : Plane→ℝ} (h1 : MemLp ω 1 volume)
    (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R→ω x=0) (b : Plane) :
    Integrable (jointDensity ω b) (volume.prod volume) := by
  have hK := integrable_interactionDensity h1 hTop h1
  have hm : AEStronglyMeasurable (jointDensity ω b) (volume.prod volume) :=
    (measurable_fst.sub measurable_const).aestronglyMeasurable.mul hK.aestronglyMeasurable
  apply (hK.norm.const_mul (max R 0+‖b‖)).mono' hm
  have hsf := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
    (ν := (volume : Measure Plane))).ae hs
  filter_upwards [hsf] with p hp
  by_cases hw : ω p.1=0
  · simp [jointDensity,interactionDensity,hw]
  · have hx : p.1∈Metric.closedBall (0 : Plane) R := by
      by_contra hn
      exact hw (hp hn)
    have hxR : ‖p.1‖≤R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    have hb : ‖p.1-b‖≤max R 0+‖b‖ :=
      (norm_sub_le _ _).trans (add_le_add (hxR.trans (le_max_left R 0)) le_rfl)
    rw [jointDensity,norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Actual weighted row/product integrability precedes singular-kernel
symmetrization; the quantitative self rate depends only on L1 mass. -/
theorem self_rate_bound {ω : Plane→ℝ} (h1 : MemLp ω 1 volume)
    (hTop : MemLp ω ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R→ω x=0) (b : Plane) :
    Integrable (rateDensity ω b) volume ∧
      ‖∫ x : Plane,rateDensity ω b x‖≤(∫ x : Plane,‖ω x‖)^2 := by
  have hJ := integrable_jointDensity h1 hTop hs b
  have hRow (x : Plane) : (∫ y : Plane,jointDensity ω b (x,y))=
      ω x • ((x-b)*canonicalVelocity ω x) := by
    change (∫ y : Plane,(x-b)*interactionDensity ω ω (x,y))=_
    rw [integral_const_mul,integral_interactionDensity_right,mul_smul_comm]
  have hRaw : Integrable (fun x : Plane=>ω x • ((x-b)*canonicalVelocity ω x)) volume :=
    hJ.integral_prod_left.congr (Eventually.of_forall hRow)
  let F : Plane×Plane→Plane := fun p=>(p.1-p.2)*interactionDensity ω ω p
  have hSym (p : Plane×Plane) : F p=jointDensity ω b p+jointDensity ω b p.swap := by
    dsimp only [F,jointDensity]
    rw [interactionDensity_swap]
    change (p.1-p.2)*interactionDensity ω ω p=
      (p.1-b)*interactionDensity ω ω p+(p.2-b)*(-interactionDensity ω ω p)
    ring
  have hJs : Integrable (fun p : Plane×Plane=>jointDensity ω b p.swap) (volume.prod volume) := hJ.swap
  have hF : Integrable F (volume.prod volume) :=
    (hJ.add hJs).congr (Eventually.of_forall (fun p=>(hSym p).symm))
  have hEq : (∫ p : Plane×Plane,F p ∂volume.prod volume)=
      ∫ x : Plane,rateDensity ω b x := by
    simp_rw [hSym]
    rw [integral_add hJ hJs,integral_prod_swap,←two_smul ℝ,integral_prod _ hJ]
    simp_rw [hRow]
    exact (integral_smul (2 : ℝ) _).symm
  have hKernel (z : Plane) : ‖z*kernel z‖≤1 := by
    rw [norm_mul,norm_kernel]
    by_cases hz : z=0
    · simp [hz]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hBound (p : Plane×Plane) : ‖F p‖≤‖ω p.1‖*‖ω p.2‖ := by
    dsimp only [F,interactionDensity]
    rw [mul_smul_comm,norm_smul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hKernel (p.1-p.2))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)
  have hMass := (memLp_one_iff_integrable.mp h1).norm
  refine ⟨hRaw.smul (2 : ℝ),?_⟩
  rw [←hEq]
  calc
    _≤∫ p : Plane×Plane,‖F p‖ ∂volume.prod volume := norm_integral_le_integral_norm _
    _≤∫ p : Plane×Plane,‖ω p.1‖*‖ω p.2‖ ∂volume.prod volume :=
      integral_mono_ae hF.norm (hMass.mul_prod hMass) (Eventually.of_forall hBound)
    _=_ := by
      simpa only [pow_two] using integral_prod_mul (μ := (volume : Measure Plane))
        (ν := (volume : Measure Plane)) (fun x : Plane=>‖ω x‖) (fun x : Plane=>‖ω x‖)

/-- For the literal four unit-probability tags with signs (+,+,-,-),
actual L1 mass is at most4Gamma before the internal16Gamma² bound. -/
theorem four_tag_bound {Γ : ℝ} (hΓ : 0≤Γ) (μ : Fin 4→Plane→ℝ)
    (h1 : ∀ i,MemLp (μ i) 1 volume) (hTop : ∀ i,MemLp (μ i) ⊤ volume)
    (hpos : ∀ i,∀ᵐ x ∂(volume : Measure Plane),0≤μ i x)
    (hmass : ∀ i,(∫ x : Plane,μ i x)=1) {R : ℝ}
    (hs : ∀ i,∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall 0 R→μ i x=0) (b : Plane) :
    let ω := ClusterEnergy.vorticity (fun i=>Γ*Vortex.ConfigurationField.strength i) μ
    (∫ x : Plane,ω x)=0 ∧ Integrable (rateDensity ω b) volume ∧
      ‖∫ x : Plane,rateDensity ω b x‖≤16*Γ^2 := by
  let w : Fin 4→ℝ := fun i=>Γ*Vortex.ConfigurationField.strength i
  let ω := ClusterEnergy.vorticity w μ
  have hw1 := ClusterEnergy.memLp_vorticity w μ h1
  have hwT := ClusterEnergy.memLp_vorticity w μ hTop
  have hsω := ClusterEnergy.support_vorticity w μ hs
  have hData := self_rate_bound hw1 hwT hsω b
  have hSigns (i : Fin 4) : |Vortex.ConfigurationField.strength i|=1 := by
    fin_cases i <;> norm_num [Vortex.ConfigurationField.strength]
  have hPoint : ∀ᵐ x ∂(volume : Measure Plane),‖ω x‖≤∑ i,Γ*μ i x := by
    filter_upwards [ae_all_iff.mpr hpos] with x hx
    change ‖∑ i,w i*μ i x‖≤_
    calc
      _≤∑ i,‖w i*μ i x‖ := norm_sum_le _ _
      _=_ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [w,Real.norm_eq_abs,abs_mul,abs_of_nonneg hΓ,hSigns,mul_one,
          abs_of_nonneg (hx i)]
  have hSumI : Integrable (fun x : Plane=>∑ i,Γ*μ i x) volume :=
    integrable_finsetSum Finset.univ (fun i _=>(memLp_one_iff_integrable.mp (h1 i)).const_mul Γ)
  have hMass : (∫ x : Plane,‖ω x‖)≤4*Γ := by
    have hh := integral_mono_ae (memLp_one_iff_integrable.mp hw1).norm hSumI hPoint
    rw [integral_finsetSum Finset.univ
      (fun i _=>(memLp_one_iff_integrable.mp (h1 i)).const_mul Γ)] at hh
    simp only [integral_const_mul,hmass,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh
    exact hh
  have hZero : (∫ x : Plane,ω x)=0 :=
    ClusterEnergy.neutral_of_unit_masses w μ h1 hmass (by
      simp [w,Fin.sum_univ_four,Vortex.ConfigurationField.strength])
  refine ⟨hZero,hData.1,hData.2.trans ?_⟩
  have hh := pow_le_pow_left₀ (integral_nonneg (fun x=>norm_nonneg (ω x))) hMass 2
  simpa only [mul_pow,show (4 : ℝ)^2=16 by norm_num] using hh

end EulerLean.Patch.CanonicalComplexSecondMomentRate
