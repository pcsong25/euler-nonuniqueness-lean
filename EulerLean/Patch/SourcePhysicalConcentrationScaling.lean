import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.SupportScale
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual source concentration bounds in the original physical coordinates

Source PDF pp.23--24, (3.11). Probability density is d^2*mu(d*y), with
divisor ONE. Existing carrier/Top moment producers establish genuine
physical and normalized weighted integrability and raw-centroid scaling
BEFORE quantitative bounds are transferred back. Variance scales by d^2,
moment24 by d^24 and the actual centered carrier radius by d.

In particular a normalized moment bound C*(eta*(1+age))^8 yields the
physical bound C*d^24*(eta*(1+age))^8, not C*(d*eta)^24. The independent
age argument and original queried physical time tin+tau*s are retained.
No restarting or age reset is used.

The static leaves consume normalized bounds as honest upstream facts.
The original-flow adapter derives current Top and positivity from actual
initial data, SAME RLF/exact transport and a genuine current finite
configuration carrier; no physical moment/centroid identity or desired
physical integrability is assumed. Reverse carrier transfer uses actual
nonsingular INVERSE dilation, not a pointwise consequence of AE equality.
No concentration/PDE/history construction or new norm budget is proved.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePhysicalConcentrationScaling
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open SourceNormalizationJetsC1
open scoped ENNReal

theorem carrier_of_normalized {d : ℝ} (hd : 0<d) {μ : Plane → ℝ} (b : Plane) (r : ℝ)
    (hs : ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall b r → density d 1 μ y=0) :
    ∀ᵐ x ∂(volume : Measure Plane), x∉Metric.closedBall (d • b) (d*r) → μ x=0 := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane)
    (inv_ne_zero hd.ne')).ae hs] with x hx
  intro hout
  have hn : d⁻¹ • x∉Metric.closedBall b r:=by
    intro hin
    apply hout
    have he : x-d • b=d • (d⁻¹ • x-b):=by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [Metric.mem_closedBall,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin) hd.le
  have hz:=hx hn
  have he : d • (d⁻¹ • x)=x:=by rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  change d^2/1*μ (d • (d⁻¹ • x))=0 at hz
  rw [he,div_one] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hd.ne')

theorem bounds_of_normalized {d : ℝ} (hd : 0<d) {μ : Plane → ℝ}
    (hTop : MemLp μ ⊤ volume) {b : Plane} {R : ℝ}
    (hCarrier : ∀ᵐ x ∂(volume : Measure Plane), x∉Metric.closedBall b R → μ x=0)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0≤μ x)
    (C η age : ℝ)
    (hVar : variance (density d 1 μ)≤C*η^2)
    (hMoment : (∫ y:Plane,density d 1 μ y*‖y-center (density d 1 μ)‖^24)≤C*(η*(1+age))^8)
    (hSupp : ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (center (density d 1 μ)) (C*SupportScale.polynomialRadius η age) → density d 1 μ y=0) :
    Integrable (fun x:Plane=>μ x • x) volume ∧
      center μ=d • center (density d 1 μ) ∧
      Integrable (fun x:Plane=>μ x*‖x-center μ‖^2) volume ∧
      0≤variance μ ∧ variance μ≤C*(d*η)^2 ∧
      Integrable (fun x:Plane=>μ x*‖x-center μ‖^24) volume ∧
      0≤(∫ x:Plane,μ x*‖x-center μ‖^24) ∧
      (∫ x:Plane,μ x*‖x-center μ‖^24)≤C*d^24*(η*(1+age))^8 ∧
      ∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (center μ) (d*C*SupportScale.polynomialRadius η age) → μ x=0 := by
  have hFirst:=SourceProbabilityMoments.centroid hd hTop hCarrier
  obtain ⟨hVI,_,hVScale,hV0,_,hMI,_,hMScale,hM0,_⟩:=
    SourceProbabilityMoments.variance_and_twentyFourth hd hTop hCarrier hpos
  have hCenter : d • center (density d 1 μ)=center μ:=by
    rw [hFirst.2.2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hVBack : variance μ=d^2*variance (density d 1 μ):=by
    rw [hVScale,←mul_assoc,←mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
  have hMBack : (∫ x:Plane,μ x*‖x-center μ‖^24)=
      d^24*(∫ y:Plane,density d 1 μ y*‖y-center (density d 1 μ)‖^24):=by
    rw [hMScale,←mul_assoc,←mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
  refine ⟨hFirst.1,hCenter.symm,hVI,hV0,?_,hMI,hM0,?_,?_⟩
  · calc
      _=d^2*variance (density d 1 μ):=hVBack
      _≤d^2*(C*η^2):=mul_le_mul_of_nonneg_left hVar (sq_nonneg d)
      _=C*(d*η)^2:=by ring
  · calc
      _=d^24*(∫ y:Plane,density d 1 μ y*‖y-center (density d 1 μ)‖^24):=hMBack
      _≤d^24*(C*(η*(1+age))^8):=mul_le_mul_of_nonneg_left hMoment (pow_nonneg hd.le 24)
      _=C*d^24*(η*(1+age))^8:=by ring
  · simpa only [hCenter,mul_assoc] using
      carrier_of_normalized hd (center (density d 1 μ)) (C*SupportScale.polynomialRadius η age) hSupp

theorem at_time {T d tin τ s : ℝ} (hd : 0<d)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
    (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ x)
    (ht : time tin τ s∈Icc (0:ℝ) T) {b : Plane} {R : ℝ}
    (hCarrier : ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall b R → μ (time tin τ s) x=0) (C η age : ℝ) :
    let ρ:=density d 1 (μ (time tin τ s))
    variance ρ≤C*η^2 →
    (∫ y:Plane,ρ y*‖y-center ρ‖^24)≤C*(η*(1+age))^8 →
    (∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (center ρ) (C*SupportScale.polynomialRadius η age) → ρ y=0) →
    Integrable (fun x:Plane=>μ (time tin τ s) x • x) volume ∧
      center (μ (time tin τ s))=d • center ρ ∧
      Integrable (fun x:Plane=>μ (time tin τ s) x*‖x-center (μ (time tin τ s))‖^2) volume ∧
      0≤variance (μ (time tin τ s)) ∧ variance (μ (time tin τ s))≤C*(d*η)^2 ∧
      Integrable (fun x:Plane=>μ (time tin τ s) x*‖x-center (μ (time tin τ s))‖^24) volume ∧
      0≤(∫ x:Plane,μ (time tin τ s) x*‖x-center (μ (time tin τ s))‖^24) ∧
      (∫ x:Plane,μ (time tin τ s) x*‖x-center (μ (time tin τ s))‖^24)≤C*d^24*(η*(1+age))^8 ∧
      ∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (center (μ (time tin τ s))) (d*C*SupportScale.polynomialRadius η age) →
          μ (time tin τ s) x=0 := by
  dsimp only
  intro hVar hMoment hSupp
  have hCurrentTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hTop _ ht).1
  have hCurrent:=ActiveTransportTransfer.properties_of_original_transport
    (hflow.inverse_at _ ht) (htr _ ht) (memLp_one_iff_integrable.mp h1) hpos
  exact bounds_of_normalized hd hCurrentTop hCarrier hCurrent.2.1 C η age hVar hMoment hSupp

end EulerLean.Patch.SourcePhysicalConcentrationScaling
