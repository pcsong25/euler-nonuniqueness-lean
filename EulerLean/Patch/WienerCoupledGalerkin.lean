/-
Actual instantaneous coupled centroid/shape finite field, source PDF82/86.
The SAME area-chart patch and actual exterior mean are evaluated at the
current center, not along a prescribed center orbit. The external shape
coefficients are genuine Fourier integrals of the proved physical area
normal operator, followed by the symmetric finite high-band projection.
Finite summability precedes each complete-space lift. Actual local field
regularity proves tested Haar L1 and real symmetry before interpretation.
The self component retains the original circulation epsilon and exact
-i*epsilon*(m-sign m) spectrum. The physical core-time center component
is eta*mean(U), hence eta^2*mean(V), with genuine self cancellation.
The state really is Plane times the finite-dimensional high-band range.
This defines the exact finite vector field and proves its physical value
and invariance. Joint local Lipschitz/time regularity, ODE existence,
cutoff-uniform estimates and identification with the transported patch
remain separate; no such property is assumed or claimed here.
-/
import EulerLean.Patch.RadialExteriorOperator
import EulerLean.Patch.WienerSelfGalerkin

noncomputable section
namespace EulerLean.Patch.WienerCoupledGalerkin
open Set MeasureTheory Metric Euler WeightedWienerSpace WienerFiniteHighBand WienerAreaChartGeometry
open FourierReconstruction CircularMultiplier RadialExteriorOperator
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle:Measure 𝕋)
local notation "E" => Space ℤ

def graph {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) : ℤ → ℂ := radialCoefficients hρ (projection N g)
def exteriorCoefficients {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) : ℤ → ℂ :=
  truncate N (fourierCoeff (fun θ:𝕋 => (areaNormal η V b (graph hρ N g) θ:ℂ)))

theorem exterior_summable {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N k : ℕ) (b : Plane) (g : E) :
    Summable (fun m => weight ρ k m*‖exteriorCoefficients hρ η V N b g m‖) :=
  truncate_summable ρ k N _

def exteriorField {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) : E :=
  ofCoefficients (weight_pos ρ 1) (exteriorCoefficients hρ η V N b g) (exterior_summable hρ η V N 1 b g)

theorem coefficients_exteriorField {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) :
    coefficients (weight ρ 1) (exteriorField hρ η V N b g)=exteriorCoefficients hρ η V N b g :=
  coefficients_ofCoefficients (weight_pos ρ 1) _ _

theorem projection_exteriorField {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) : projection N (exteriorField hρ η V N b g)=exteriorField hρ η V N b g := by
  apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
  rw [coefficients_projection,coefficients_exteriorField]
  exact truncate_idempotent _ _

theorem exterior_mem_range {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) : exteriorField hρ η V N b g∈(projection N).toLinearMap.range :=
  ⟨exteriorField hρ η V N b g,projection_exteriorField hρ η V N b g⟩

theorem graph_data {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) (hg : ‖g‖≤1/64) :
    Summable (fun m => ‖graph hρ N g m‖) ∧
      Summable (fun m:ℤ => |(m:ℝ)| *‖graph hρ N g m‖) ∧ (∑' m,‖graph hρ N g m‖)<1 := by
  have hp := (norm_projection_le N g).trans hg
  have hc := WienerAreaChart.coordinate_spec hρ (projection N g) hp
  have hv : ‖WienerAreaChart.coordinate hρ (projection N g)‖≤1/16 := by linarith only [hp,hc.1]
  exact ⟨WienerRadialChart.coefficient_summability hρ _,WienerRadialChart.derivative_summability hρ _,
    WienerRadialChart.coefficient_sum_small hρ _ hv⟩

theorem fourier_real_symmetry {F : 𝕋 → ℝ} (hF : Integrable (fun θ => (F θ:ℂ)) Haar) (m : ℤ) :
    fourierCoeff (fun θ => (F θ:ℂ)) (-m)=star (fourierCoeff (fun θ => (F θ:ℂ)) m) := by
  have hi := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hF.fourier_smul (-m))
  change (∫ θ:𝕋, fourier (- -m) θ • (F θ:ℂ) ∂Haar)=
    Complex.conjCLE.toContinuousLinearMap (∫ θ:𝕋,fourier (-m) θ • (F θ:ℂ) ∂Haar)
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [neg_neg,smul_eq_mul,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    map_mul,Complex.conj_ofReal,fourier_neg,Complex.conj_conj]

theorem exterior_reality {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) (hg : ‖g‖≤1/64)
    {S : Set Plane} {V : Plane → Plane} (hV : ContinuousOn V S)
    {b : Plane} {R η : ℝ} (hball : closedBall b R⊆S) (hη : 0<η) (hηR : η≤R/4) (m : ℤ) :
    exteriorCoefficients hρ η V N b g (-m)=star (exteriorCoefficients hρ η V N b g m) := by
  have hf := graph_data hρ N g hg
  have hi := integrable_areaNormal hf.1 hf.2.2 hV hball hη hηR
  exact truncate_reality N (fourier_real_symmetry hi) m

def shapeField {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane → Plane) (N : ℕ) (b : Plane) (g : E) : E :=
  WienerSelfGalerkin.selfField hρ ε N g+exteriorField hρ η V N b g

theorem shape_mem_range {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane → Plane)
    (N : ℕ) (b : Plane) (g : E) : shapeField hρ η ε V N b g∈(projection N).toLinearMap.range :=
  (projection N).toLinearMap.range.add_mem (WienerSelfGalerkin.selfField_mem_range hρ ε N g)
    (exterior_mem_range hρ η V N b g)

abbrev State (N : ℕ) := Plane × (projection N).toLinearMap.range

theorem finiteDimensional_state (N : ℕ) : FiniteDimensional ℝ (State N) := by
  have := WienerSelfGalerkin.finiteDimensional_range_real N
  infer_instance

def field {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane) (N : ℕ)
    (ζ : ℝ) (a : State N) : State N :=
  (η • mean η (V (η^2*ζ)) a.1 (graph hρ N a.2),
    ⟨shapeField hρ η ε (V (η^2*ζ)) N a.1 a.2,shape_mem_range hρ η ε _ N a.1 a.2⟩)

theorem field_coefficients {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : State N) :
    coefficients (weight ρ 1) ((field hρ η ε V N ζ a).2:E)=
      WienerSelfGalerkin.selfCoefficients hρ ε N a.2+exteriorCoefficients hρ η (V (η^2*ζ)) N a.1 a.2 := by
  simp only [field,shapeField,WeightedWienerAlgebra.coefficients_add,
    WienerSelfGalerkin.coefficients_selfField,coefficients_exteriorField]

theorem field_reality {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : State N) (hg : ‖(a.2:E)‖≤1/64)
    (hr : WienerReality.reality (a.2:E)=(a.2:E))
    {S : Set Plane} (hV : ContinuousOn (V (η^2*ζ)) S)
    {R : ℝ} (hball : closedBall a.1 R⊆S) (hη : 0<η) (hηR : η≤R/4) :
    WienerReality.reality ((field hρ η ε V N ζ a).2:E)=((field hρ η ε V N ζ a).2:E) := by
  have he : WienerReality.reality (exteriorField hρ η (V (η^2*ζ)) N a.1 a.2)=
      exteriorField hρ η (V (η^2*ζ)) N a.1 a.2 := by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
    rw [WienerReality.coefficients_reality (weight ρ 1) (WienerReality.even_weight ρ 1),coefficients_exteriorField]
    funext m
    simp only [WienerReality.coefficientReflection,exterior_reality hρ N a.2 hg hV hball hη hηR m,star_star]
  change WienerReality.reality (WienerSelfGalerkin.selfField hρ ε N a.2+
    exteriorField hρ η (V (η^2*ζ)) N a.1 a.2)=_
  rw [WienerReality.reality_add,WienerSelfGalerkin.selfField_reality hρ ε N a.2 hg hr,he]
  rfl

theorem physical_centroid {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g : E) (hg : ‖g‖≤1/64)
    (hr : WienerReality.reality g=g) (η : ℝ) (b : Plane) :
    let μ := RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N g))
    Integrable (fun y:Plane => μ y • (b+η • y)) volume ∧ (∫ y:Plane,μ y • (b+η • y))=b := by
  dsimp only
  have hp := (norm_projection_le N g).trans hg
  have hpr : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hr]
  have hm := unit_mass hρ _ hp (projection_low N g) hpr
  have hc := centered hρ _ hp (projection_low N g) hpr
  have he (y : Plane) : RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N g)) y • (b+η • y)=
      RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N g)) y • b+
        η • (RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N g)) y • y) := by
    rw [smul_add,smul_comm _ η]
  simp_rw [he]
  refine ⟨(hm.1.smul_const b).add (hc.1.smul η),?_⟩
  have ha := integral_add (hm.1.smul_const b) (hc.1.smul η)
  simp only [Pi.smul_apply] at ha
  change (∫ y:Plane,RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (projection N g))) y • b+
    η • (RadialAreaCentroid.density (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ (projection N g))) y • y))=b
  rw [ha,integral_smul_const,hm.2,one_smul,integral_smul,hc.2,smul_zero,add_zero]

theorem field_centroid_scaling {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : State N) :
    (field hρ η ε V N ζ a).1=η^2 •
      (∫ y:Plane,RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N a.2)) y •
        V (η^2*ζ) (a.1+η • y)) := by
  change η • (∫ y:Plane,RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N a.2)) y •
    (η • V (η^2*ζ) (a.1+η • y)))=_
  simp_rw [smul_comm (RadialAreaCentroid.density _ _) η]
  rw [integral_smul,smul_smul,pow_two]

theorem field_centroid {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : ℝ → Plane → Plane)
    (N : ℕ) (ζ : ℝ) (a : State N) (hg : ‖(a.2:E)‖≤1/64)
    (hr : WienerReality.reality (a.2:E)=(a.2:E))
    {S : Set Plane} (hS : IsOpen S) (hV : DifferentiableOn ℝ (V (η^2*ζ)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    {R A : ℝ} (hR : 0<R) (hball : closedBall a.1 R⊆S)
    (hA : ∀ x∈sphere a.1 R, ‖fderiv ℝ (V (η^2*ζ)) x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    let μ := RadialAreaCentroid.density (FourierRadialConstraints.profile (graph hρ N a.2))
    (∫ y:Plane,μ y)=1 ∧
      Integrable (fun y:Plane => μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (η^2*ζ) (a.1+η • y))) volume ∧
      (field hρ η ε V N ζ a).1=η •
        (∫ y:Plane,μ y • (canonicalVelocity (fun z => ε*μ z) y+η • V (η^2*ζ) (a.1+η • y))) := by
  dsimp only
  have hp := (norm_projection_le N (a.2:E)).trans hg
  have hpr : WienerReality.reality (projection N (a.2:E))=projection N (a.2:E) := by
    rw [projection_reflection,hr]
  have hf := graph_data hρ N (a.2:E) hg
  have hreal := radial_reality hρ _ hp hpr
  have hm := full_velocity_mean hf.1 hreal hf.2.2 hS hV hdiv hcurl hR hball hA hη hηR ε
  refine ⟨(unit_mass hρ _ hp (projection_low N _) hpr).2,hm.1,?_⟩
  change η • mean η (V (η^2*ζ)) a.1 (graph hρ N a.2)=_
  rw [hm.2]

end EulerLean.Patch.WienerCoupledGalerkin
