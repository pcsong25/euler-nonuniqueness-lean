import EulerLean.Patch.WienerAdmissibleSelfField

/-!
# Original physical profiles from actual normalized source charts

Source PDF23 (3.11), PDF27 (3.18), and PDF47--48 (5.12). The probability
normalization is literally d^2*mu(d*y), with circulation divisor ONE.
The existing exact radial-profile scaling is reused. A nonsingular INVERSE
dilation transfers actual AE normalized profiles before identifying the
original physical density; AE equality is never applied pointwise.

Small real high-mode charts derive BOTH physical and normalized weighted
first-moment integrability before actual raw-center identities and the
physical SAME-a representation. The selected admissibility consumer
obtains its normalized chart and all guards from the existing proved
intrinsic-mode/deformation theorem; no physical profile, centroid, graph,
current norm, transport or new Euler factory certificate is supplied.

The time parameter is untouched. For actual source histories the caller
passes mu(tin+tau*s) as the original path, retaining that exact physical
query, original disk age, fixed axes and a=d*eta. No time or circulation
rescaling, restarting, relative estimate or source (5.22) is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePhysicalProfileScaling
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling
open WeightedWienerSpace WienerAreaChart CircularMultiplier CorrectedEnergyStatic
open scoped Topology
local notation "E"=>Space ℤ

/-- Inverse spatial normalization recovers the ORIGINAL probability density
pointwise. No measurability or a.e. representative choice is needed here. -/
theorem density_inverse {d : ℝ} (hd : 0<d) (μ : Plane→ℝ) :
    WienerAdmissibleSelfField.physicalDensity d (density d 1 μ)=μ := by
  funext x
  simp only [WienerAdmissibleSelfField.physicalDensity,density,div_one,smul_smul,
    mul_inv_cancel₀ hd.ne',one_smul,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd.ne',one_pow,one_mul]

/-- Genuine inverse-dilation pullback of an AE normalized radial profile.
The center remains d times the specified normalized center at this step. -/
theorem profile_of_normalized {d η : ℝ} (hd : 0<d) (hη : 0<η)
    {μ : Plane→ℝ} (b : Plane) (R : ℝ→ℝ)
    (hProfile : density d 1 μ=ᵐ[volume] TranslatedRadialDensityPath.density η b R) :
    μ=ᵐ[volume] TranslatedRadialDensityPath.density (d*η) (d • b) R := by
  have hAE : WienerAdmissibleSelfField.physicalDensity d (density d 1 μ)=ᵐ[volume]
      WienerAdmissibleSelfField.physicalDensity d (TranslatedRadialDensityPath.density η b R) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane)
      (inv_ne_zero hd.ne')).ae hProfile] with x hx
    change (d⁻¹^2/1)*density d 1 μ (d⁻¹ • x)=
      (d⁻¹^2/1)*TranslatedRadialDensityPath.density η b R (d⁻¹ • x)
    rw [hx]
  rw [density_inverse hd,WienerAdmissibleSelfField.physical_profile hd hη] at hAE
  exact hAE

/-- A true small real/high chart gives genuine weighted first integrability
on BOTH scales before the original physical raw-center representation. -/
theorem chart_of_normalized {d η ρ : ℝ} (hd : 0<d) (hη : 0<η) (hρ : 0≤ρ)
    {μ : Plane→ℝ} (b : Plane) (g : E) (hg : ‖g‖≤1/64)
    (hHigh : WienerProjections.low g=0) (hReal : WienerReality.reality g=g)
    (hProfile : density d 1 μ=ᵐ[volume] TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (coordinate hρ g))) :
    Integrable (fun x:Plane=>μ x • x) volume ∧
    Integrable (fun y:Plane=>density d 1 μ y • y) volume ∧
    center (density d 1 μ)=b ∧ center μ=d • b ∧
    μ=ᵐ[volume] TranslatedRadialDensityPath.density (d*η) (center μ)
      (WienerRadialChart.radius hρ (coordinate hρ g)) := by
  have hN := WienerIntrinsicProfile.firstMoment_eq hη
    (show WienerIntrinsicProfile.Represents η (density d 1 μ) ρ b g from
      ⟨hρ,hg,hHigh,hReal,hProfile⟩)
  have hP := profile_of_normalized hd hη b _ hProfile
  have hM := WienerIntrinsicProfile.firstMoment_eq (mul_pos hd hη)
    (show WienerIntrinsicProfile.Represents (d*η) μ ρ (d • b) g from
      ⟨hρ,hg,hHigh,hReal,hP⟩)
  refine ⟨hM.1,hN.1,hN.2,hM.2,?_⟩
  rw [show center μ=d • b from hM.2]
  exact hP

/-- Existing actual admissibility and intrinsic-mode outputs derive the
physical SAME-a profile at the original raw center, without a profile input. -/
theorem of_admissible {H d η ε κ Λ J Q₀ L ρ : ℝ}
    (hd : 0<d) (hη : 0<η) (hρ : 0≤ρ) (hκ : 0<κ) (hCap : J*η^2≤1/1024)
    {V : ℝ→Plane→Plane} {μ : ℝ→Plane→ℝ}
    (hAd : ∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L
      V (fun s=>density d 1 (μ s)) t)
    (hRange : ∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g : Icc (0:ℝ) H→E)
    (hModes : ∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g t)=
      WienerIntrinsicProfile.modes η (density d 1 (μ t))) (t : Icc (0:ℝ) H) :
    WienerReality.reality (g t)=g t ∧ WienerProjections.low (g t)=0 ∧ ‖g t‖≤J*η^2 ∧ ‖g t‖≤1/64 ∧
    Integrable (fun x:Plane=>μ t x • x) volume ∧
    Integrable (fun y:Plane=>density d 1 (μ t) y • y) volume ∧
    center (μ t)=d • center (density d 1 (μ t)) ∧
    μ t=ᵐ[volume] TranslatedRadialDensityPath.density (d*η) (center (μ t))
      (WienerRadialChart.radius hρ (coordinate hρ (g t))) := by
  have hDef := WienerAdmissibleDeformation.bounds hρ hη hκ hCap hAd hRange g hModes t
  have hSmall : ‖g t‖≤1/64 := hDef.2.2.1.trans (hCap.trans (by norm_num))
  have hProfile : density d 1 (μ t)=ᵐ[volume] TranslatedRadialDensityPath.density η
      (center (density d 1 (μ t))) (WienerRadialChart.radius hρ (coordinate hρ (g t))) :=
    hDef.2.2.2.1
  have hP := chart_of_normalized hd hη hρ _ (g t) hSmall hDef.2.1 hDef.1 hProfile
  exact ⟨hDef.1,hDef.2.1,hDef.2.2.1,hSmall,hP.1,hP.2.1,hP.2.2.2.1,hP.2.2.2.2⟩

end EulerLean.Patch.SourcePhysicalProfileScaling
