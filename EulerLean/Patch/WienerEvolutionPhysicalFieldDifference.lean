import EulerLean.Patch.SourcePhysicalProfileScaling
import EulerLean.Patch.WienerSourceContract
import EulerLean.Patch.FiniteSourceVelocityHessianDifference

/-!
# Actual source evolutions give physical two-center field differences

Source PDF27 (3.16), (3.18) and PDF47--48 (5.12). The literal proved
source Evolution output supplies the SAME selected graph at every closed
source-clock query. Its actual profile, real/high modes and small norm
are derived from that output, with no incoming admissibility or profile.
Both normalized and original physical first-weighted integrabilities
precede the raw-center scaling and the original SAME-a representation.

The genuine smaller-strip order-two sum implies order-one summability;
subtracting the two actual coefficient arrays gives a true graph-distance
sum before the physical comparison applies. The source radius is a=d*eta,
and the original signed circulation retains its absolute value. All six
original K/DK/D2K rows and actual spatial differentiability precede the
three bounds. Relative displacement is exactly (x1-b1)-(x2-b2), with b_i
the original physical raw centers, without translating either field.

The path parameter is untouched: a hierarchy caller supplies its original
mu(tin+tau*s) path and the corresponding already proved Evolution output.
No flow/factory is selected here, no relative envelope is assumed, and no
forcing closure, weighted (5.22), shooting or new PDE existence is claimed.
The local operator instances are the standard canonical CLM structures.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerEvolutionPhysicalFieldDifference
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open WeightedWienerSpace CircularMultiplier
open scoped Topology
local notation "E"=>Space ℤ

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-- Selected Evolution data derive both first moments and the physical profile. -/
theorem physical_data_of_evolution {d η H ε κ Λ J : ℝ}
    (hd : 0<d) (hη : 0<η) (hκ : 0<κ) (hCap : J*η^2≤1/1024)
    {μ : ℝ→Plane→ℝ} {V : ℝ→Plane→Plane} {G : ℝ→E}
    (hE : WienerSourceContract.Evolution (η:=η) (H:=H) (ε:=ε) (Λ:=Λ) (J:=J)
      hκ (fun s=>density d 1 (μ s)) V G) (t : Icc (0:ℝ) H) :
    let g:=G (t/η^2)
    WienerReality.reality g=g ∧ WienerProjections.low g=0 ∧ ‖g‖≤J*η^2 ∧ ‖g‖≤1/64 ∧
    Integrable (fun x:Plane=>μ t x • x) volume ∧
    Integrable (fun y:Plane=>density d 1 (μ t) y • y) volume ∧
    center (μ t)=d • center (density d 1 (μ t)) ∧
    μ t=ᵐ[volume] TranslatedRadialDensityPath.density (d*η) (center (μ t))
      (WienerRadialChart.radius (by positivity : 0≤κ/4)
        (WienerAreaChart.coordinate (by positivity : 0≤κ/4) g)) ∧
    Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖coefficients (weight (κ/4) 1) g m‖) := by
  dsimp only
  have hP := hE.2.2.2.2.2.2.2 t
  have hSmall : ‖G (t/η^2)‖≤1/64 := hP.2.2.1.trans (hCap.trans (by norm_num))
  have hProfile : density d 1 (μ t)=ᵐ[volume] TranslatedRadialDensityPath.density η
      (center (density d 1 (μ t)))
      (WienerRadialChart.radius (by positivity : 0≤κ/4)
        (WienerAreaChart.coordinate (by positivity : 0≤κ/4) (G (t/η^2)))) := hP.2.2.2.1
  have hPhysical := SourcePhysicalProfileScaling.chart_of_normalized hd hη
    (by positivity : 0≤κ/4) _ _ hSmall hP.2.1 hP.1 hProfile
  have hSum := (WienerNormalRemainder.summable_lower (k:=1) hP.2.2.2.2.2.1).1
  exact ⟨hP.1,hP.2.1,hP.2.2.1,hSmall,hPhysical.1,hPhysical.2.1,
    hPhysical.2.2.2.1,hPhysical.2.2.2.2,hSum⟩

/-- All three physical field orders from TWO actual source Evolution outputs. -/
theorem bounds {d η H ε κ Λ J ell : ℝ}
    (hd : 0<d) (hη : 0<η) (hκ : 0<κ) (hCap : J*η^2≤1/1024)
    (hΛ : 0≤Λ) (hTime : Λ*H≤κ/4) (hell : 0<ell) (hfar : 4*(d*η)≤ell)
    {μ : Fin 2→ℝ→Plane→ℝ} {V : Fin 2→ℝ→Plane→Plane} {G : Fin 2→ℝ→E}
    (hE : ∀i,WienerSourceContract.Evolution (η:=η) (H:=H) (ε:=ε) (Λ:=Λ) (J:=J)
      hκ (fun s=>density d 1 (μ i s)) (V i) (G i))
    (t : Icc (0:ℝ) H) (Γ : ℝ) (x₁ x₂ : Plane)
    (hx₁ : ell≤‖x₁-center (μ 0 t)‖) (hx₂ : ell≤‖x₂-center (μ 1 t)‖) :
    let F:=canonicalVelocity (fun y=>Γ*μ 0 t y)
    let K:=canonicalVelocity (fun y=>Γ*μ 1 t y)
    let D:=wienerNorm (κ/2-Λ*t) 1
      (coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)))
    (∀i,Integrable (fun x:Plane=>μ i t x • x) volume ∧
      Integrable (fun y:Plane=>density d 1 (μ i t) y • y) volume ∧
      center (μ i t)=d • center (density d 1 (μ i t))) ∧
    Summable (fun m=>weight (κ/2-Λ*t) 1 m*
      ‖coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)) m‖) ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • kernel (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • kernel (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • KernelGradient.gradient (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • KernelGradient.gradient (x₂-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 0 t y) • KernelSecondOperator.secondOperator (x₁-y)) volume ∧
    Integrable (fun y:Plane=>(Γ*μ 1 t y) • KernelSecondOperator.secondOperator (x₂-y)) volume ∧
    DifferentiableAt ℝ F x₁ ∧ DifferentiableAt ℝ K x₂ ∧
    DifferentiableAt ℝ (fderiv ℝ F) x₁ ∧ DifferentiableAt ℝ (fderiv ℝ K) x₂ ∧
    ‖F x₁-K x₂‖≤|Γ| *((4/ell^2)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
      (4224*(d*η)^2/ell^3)*D) ∧
    ‖fderiv ℝ F x₁-fderiv ℝ K x₂‖≤|Γ| *((16/ell^3)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
      (4224*(d*η)^2/ell^4)*D) ∧
    ‖fderiv ℝ (fderiv ℝ F) x₁-fderiv ℝ (fderiv ℝ K) x₂‖≤
      |Γ| *((96/ell^4)*‖(x₁-center (μ 0 t))-(x₂-center (μ 1 t))‖+
        (8448*(d*η)^2/ell^5)*D) := by
  dsimp only
  have hP (i:Fin 2) := physical_data_of_evolution hd hη hκ hCap (hE i) t
  have hSum : Summable (fun m=>weight (κ/2-Λ*t) 1 m*
      ‖coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)) m‖) := by
    rw [WienerLogDifference.coefficients_sub]
    exact (RadialExteriorMonomialBounds.sub_bound (hP 0).2.2.2.2.2.2.2.2
      (hP 1).2.2.2.2.2.2.2.2).1
  have hβ : 0≤κ/2-Λ*t := by
    have hT := (mul_le_mul_of_nonneg_left t.property.2 hΛ).trans hTime
    linarith only [hT,hκ]
  have h := FiniteSourceVelocityHessianDifference.bounds ({()}:Finset Unit)
    (fun _=>κ/4) (fun _=>κ/2-Λ*t) (fun _=>d*η) (fun _=>ell) (fun _=>Γ)
    (fun _=>center (μ 0 t)) (fun _=>center (μ 1 t)) x₁ x₂
    (fun _ _=>by positivity) (fun _ _=>hβ) (fun _ _=>mul_pos hd hη)
    (fun _ _=>hell) (fun _ _=>hfar) (fun _ _=>hx₁) (fun _ _=>hx₂)
    (fun _=>G 0 (t/η^2)) (fun _=>G 1 (t/η^2))
    (fun _ _=>(hP 0).2.2.2.1) (fun _ _=>(hP 1).2.2.2.1)
    (fun _ _=>(hP 0).2.1) (fun _ _=>(hP 0).1)
    (fun _ _=>(hP 1).2.1) (fun _ _=>(hP 1).1) (fun _ _=>hSum)
    (fun _=>μ 0 t) (fun _=>μ 1 t)
    (fun _ _=>(hP 0).2.2.2.2.2.2.2.1) (fun _ _=>(hP 1).2.2.2.2.2.2.2.1)
  simp only [Finset.sum_singleton] at h
  have hRows := h.1 () (Finset.mem_singleton_self ())
  exact ⟨fun i=>⟨(hP i).2.2.2.2.1,(hP i).2.2.2.2.2.1,(hP i).2.2.2.2.2.2.1⟩,
    hSum,hRows.1,hRows.2.1,hRows.2.2.1,hRows.2.2.2.1,hRows.2.2.2.2.1,hRows.2.2.2.2.2,
    h.2⟩

end EulerLean.Patch.WienerEvolutionPhysicalFieldDifference
