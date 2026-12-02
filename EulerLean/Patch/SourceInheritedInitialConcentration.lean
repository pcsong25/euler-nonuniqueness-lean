import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceLogEnergyScaling
import EulerLean.Patch.SourceNormalizedDiskRearrangement
import EulerLean.Patch.SupportScale

/-!
# Genuine inherited initial concentration data at the original elapsed age

Source PDF pp.24,35--36. Probability components are d^2*mu(d*y), with
circulation divisor ONE. Variance scales by d^-2; logarithmic deficit is
INVARIANT. The physical incoming budget is therefore Var+d^2*D<=C*a^2,
not an unweighted variance-plus-deficit bound. All physical and normalized
weighted moments and product log rows are genuinely integrable BEFORE
scaling identities are used. The SAME C and actual age are preserved.

The original-transport corollary derives current memberships/probability
and normalized disk rearrangement from the original translated initial
disk and SAME RLF/exact transport. At t0 the tag is a REARRANGEMENT, not
asserted to be a disk or have zero deficit. The inherited moment/support
budgets remain honest inputs from the previous stopped concentration.
No new concentration law, compact-representative factory or age reset is
introduced; the existing essential-initial adapter handles that factory.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceInheritedInitialConcentration
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open LogEnergyIntegrability
open scoped ENNReal

theorem bounds {d a C age : ℝ} (hd : 0<d) (ha : 0<a) (_hC : 0≤C) (_hAge : 0≤age)
    {μ : Plane→ℝ} (h1 : MemLp μ 1 volume) (hTop : MemLp μ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0≤μ x) (hmass : (∫ x : Plane, μ x)=1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (center μ) (d*(C*SupportScale.polynomialRadius (a/d) age)) → μ x=0)
    (hBudget : variance μ+d^2*deficit a μ≤C*a^2)
    (h24 : (∫ x : Plane, μ x*‖x-center μ‖^24)≤C*d^24*((a/d)*(1+age))^8) :
    Integrable (fun x : Plane => μ x • x) volume ∧
      Integrable (fun y : Plane => density d 1 μ y • y) volume ∧
      center (density d 1 μ)=d⁻¹ • center μ ∧
      Integrable (fun x : Plane => μ x*‖x-center μ‖^2) volume ∧
      Integrable (fun y : Plane => density d 1 μ y*‖y-center (density d 1 μ)‖^2) volume ∧
      Integrable (fun x : Plane => μ x*‖x-center μ‖^24) volume ∧
      Integrable (fun y : Plane => density d 1 μ y*‖y-center (density d 1 μ)‖^24) volume ∧
      Integrable (fun p : Plane×Plane => logKernel (p.1-p.2)*μ p.1*μ p.2) (volume.prod volume) ∧
      Integrable (fun p : Plane×Plane => logKernel (p.1-p.2)*density d 1 μ p.1*density d 1 μ p.2)
        (volume.prod volume) ∧
      deficit (a/d) (density d 1 μ)=deficit a μ ∧
      0≤variance (density d 1 μ) ∧
      variance (density d 1 μ)+deficit (a/d) (density d 1 μ)≤C*(a/d)^2 ∧
      0≤(∫ y : Plane, density d 1 μ y*‖y-center (density d 1 μ)‖^24) ∧
      (∫ y : Plane, density d 1 μ y*‖y-center (density d 1 μ)‖^24)≤C*((a/d)*(1+age))^8 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y∉Metric.closedBall (center (density d 1 μ)) (C*SupportScale.polynomialRadius (a/d) age) →
          density d 1 μ y=0) := by
  obtain ⟨hFP,hFN,hCenter⟩ := SourceProbabilityMoments.centroid hd hTop hs
  obtain ⟨hVP,hVN,hVE,hV0,hVN0,h24P,h24N,h24E,h240,h24N0⟩ :=
    SourceProbabilityMoments.variance_and_twentyFourth hd hTop hs hpos
  obtain ⟨hLP,hLN,hDP,hDN,hDE⟩ := SourceLogEnergyScaling.deficit_dilation hd ha h1 hTop hmass hs
  have hBudgetN : variance (density d 1 μ)+deficit (a/d) (density d 1 μ)≤C*(a/d)^2 := by
    rw [hVE,hDE]
    calc
      _=(d⁻¹)^2*(variance μ+d^2*deficit a μ) := by field_simp [hd.ne']
      _≤(d⁻¹)^2*(C*a^2) := mul_le_mul_of_nonneg_left hBudget (sq_nonneg _)
      _=C*(a/d)^2 := by field_simp
  have h24Bound : (∫ y : Plane, density d 1 μ y*‖y-center (density d 1 μ)‖^24)≤
      C*((a/d)*(1+age))^8 := by
    rw [h24E]
    apply (mul_le_mul_of_nonneg_left h24 (pow_nonneg (inv_nonneg.mpr hd.le) 24)).trans_eq
    field_simp [hd.ne']
  have hCarrier := SourceProbabilityMoments.carrier hd hs
  have hRadius : (d*(C*SupportScale.polynomialRadius (a/d) age))/d=
      C*SupportScale.polynomialRadius (a/d) age := by field_simp
  rw [hRadius,←hCenter] at hCarrier
  exact ⟨hFP,hFN,hCenter,hVP,hVN,h24P,h24N,hLP,hLN,hDE,hVN0,hBudgetN,h24N0,h24Bound,hCarrier⟩

theorem at_time {d a C τ T : ℝ} (hd : 0<d) (ha : 0<a) (hC : 0≤C) (hτ : 0<τ)
    {u X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ→Plane→ℝ} {μ₀ : Plane→ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X) {b0 : Plane}
    (hDisk : μ₀ =ᵐ[volume] fun x => DiskDensity.density a (x-b0))
    (t0 : ℝ) (ht0 : t0∈Icc (0 : ℝ) T)
    (hs : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (center (μ t0)) (d*(C*SupportScale.polynomialRadius (a/d) (t0/τ))) → μ t0 x=0)
    (hBudget : variance (μ t0)+d^2*deficit a (μ t0)≤C*a^2)
    (h24 : (∫ x : Plane, μ t0 x*‖x-center (μ t0)‖^24)≤C*d^24*((a/d)*(1+t0/τ))^8) :
    0≤t0/τ ∧ AEMeasurable (density d 1 (μ t0)) volume ∧
      Measure.map (density d 1 (μ t0)) volume=Measure.map (DiskDensity.density (a/d)) volume ∧
      (∀ p : ℝ≥0∞, MemLp (density d 1 (μ t0)) p volume) ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0≤density d 1 (μ t0) y) ∧
      (∀ᵐ y ∂(volume : Measure Plane), density d 1 (μ t0) y≤(Real.pi*(a/d)^2)⁻¹) ∧
      (∫ y : Plane, density d 1 (μ t0) y)=1 ∧
    Integrable (fun x : Plane => (μ t0) x • x) volume ∧
      Integrable (fun y : Plane => density d 1 (μ t0) y • y) volume ∧
      center (density d 1 (μ t0))=d⁻¹ • center (μ t0) ∧
      Integrable (fun x : Plane => (μ t0) x*‖x-center (μ t0)‖^2) volume ∧
      Integrable (fun y : Plane => density d 1 (μ t0) y*‖y-center (density d 1 (μ t0))‖^2) volume ∧
      Integrable (fun x : Plane => (μ t0) x*‖x-center (μ t0)‖^24) volume ∧
      Integrable (fun y : Plane => density d 1 (μ t0) y*‖y-center (density d 1 (μ t0))‖^24) volume ∧
      Integrable (fun p : Plane×Plane => logKernel (p.1-p.2)*(μ t0) p.1*(μ t0) p.2) (volume.prod volume) ∧
      Integrable (fun p : Plane×Plane => logKernel (p.1-p.2)*density d 1 (μ t0) p.1*density d 1 (μ t0) p.2)
        (volume.prod volume) ∧
      deficit (a/d) (density d 1 (μ t0))=deficit a (μ t0) ∧
      0≤variance (density d 1 (μ t0)) ∧
      variance (density d 1 (μ t0))+deficit (a/d) (density d 1 (μ t0))≤C*(a/d)^2 ∧
      0≤(∫ y : Plane, density d 1 (μ t0) y*‖y-center (density d 1 (μ t0))‖^24) ∧
      (∫ y : Plane, density d 1 (μ t0) y*‖y-center (density d 1 (μ t0))‖^24)≤C*((a/d)*(1+(t0/τ)))^8 ∧
      (∀ᵐ y ∂(volume : Measure Plane),
        y∉Metric.closedBall (center (density d 1 (μ t0))) (C*SupportScale.polynomialRadius (a/d) (t0/τ)) →
          density d 1 (μ t0) y=0) := by
  have hAge : 0≤t0/τ := div_nonneg ht0.1 hτ.le
  have hCurrent := SourceNormalizedDiskRearrangement.properties_at (d := 1) (by norm_num) ha hflow htr hDisk t0 ht0
  have hOne : density 1 1 (μ t0)=μ t0 := by
    funext x
    simp only [density,one_pow,div_one,one_smul,one_mul]
  rw [hOne] at hCurrent
  have hR := SourceNormalizedDiskRearrangement.rearrangement_at hd ha hflow htr hDisk t0 ht0
  have hProps := SourceNormalizedDiskRearrangement.properties_at hd ha hflow htr hDisk t0 ht0
  have hBounds := bounds hd ha hC hAge (hCurrent.1 1) (hCurrent.1 ⊤)
    hCurrent.2.1 hCurrent.2.2.2 hs hBudget h24
  exact ⟨hAge,hR.1,hR.2,hProps.1,hProps.2.1,hProps.2.2.1,hProps.2.2.2,hBounds⟩

end EulerLean.Patch.SourceInheritedInitialConcentration
