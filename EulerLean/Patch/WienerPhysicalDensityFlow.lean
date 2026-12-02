import EulerLean.Patch.TranslatedRadialDensityPath
import EulerLean.Patch.WienerOsgoodBoundaryImage
import EulerLean.Patch.WienerGalerkinDiskState
import EulerLean.Patch.DiskExteriorMean
import EulerLean.Euler.PrescribedExteriorRegularFlow

/-!
# The actual Wiener chart supplies a prescribed physical patch flow

Source PDF82/86. The core time s and physical time tau satisfy tau=eta^2*s.
The literal signed physical density is epsilon*eta^-2 times the selected
pi^-1 radial indicator at (x-c(s))/eta. Only actual closed-time continuous
coefficient and center paths, the proved small chart regime and a smooth
compact PHYSICAL spacetime stream are used. In particular no smoothness
of a stream transformed by the moving center is asserted or assumed.

The actual selected radius is jointly continuous by the already proved
chart evaluation theorem. Its genuine uniform bound precedes application
of the radial null-boundary/DCT density path. All finite-p strong paths,
memberships including infinity, joint measurability and a finite uniform
L1/top bound are therefore derived. They construct the explicit original
physical prescribed-flow maps, before any density transport conclusion.
No velocity/flow, current norm, probability, PDE or transport oracle is an
input. Transport and contour identification remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.WienerPhysicalDensityFlow
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology ENNReal
local notation "E" => Space ℤ

def density {ρ:ℝ} (hρ:0≤ρ) (ε η:ℝ) (g:ℝ→E) (c:ℝ→Plane) (τ:ℝ) (x:Plane):ℝ :=
  ε*TranslatedRadialDensityPath.density η (c (τ/η^2))
    (WienerRadialChart.radius hρ (coordinate hρ (g (τ/η^2)))) x

theorem clock_mem {η T τ:ℝ} (hη:0<η) (hτ:τ∈Icc (0:ℝ) (η^2*T)):
    τ/η^2∈Icc (0:ℝ) T := by
  refine ⟨div_nonneg hτ.1 (sq_nonneg η),(div_le_iff₀ (sq_pos_of_pos hη)).mpr ?_⟩
  simpa only [mul_comm T] using hτ.2

theorem continuous_radius {ρ η T:ℝ} (hρ:0<ρ) (hη:0<η) {g:ℝ→E}
    (hg:ContinuousOn g (Icc 0 T)) (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖<1/64):
    Continuous (fun p:Icc (0:ℝ) (η^2*T)×ℝ=>
      WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((p.1:ℝ)/η^2))) p.2) := by
  let F:ℝ×ℝ→ℝ:=fun p=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g p.1)) p.2
  have hF:ContinuousOn F (Icc 0 T ×ˢ univ):=
    WienerOsgoodBoundaryImage.continuousOn_radius hρ hg hsmall
  have hc:Continuous (fun p:Icc (0:ℝ) (η^2*T)×ℝ=>((p.1:ℝ)/η^2,p.2)) := by
    fun_prop
  have hh:Continuous (fun p:Icc (0:ℝ) (η^2*T)×ℝ=>F ((p.1:ℝ)/η^2,p.2)):=
    hF.comp_continuous hc (fun p=>⟨clock_mem hη p.1.2,mem_univ _⟩)
  exact hh

section Paths
variable {ρ ε η T:ℝ} (hρ:0<ρ) (hη:0<η) {g:ℝ→E} {c:ℝ→Plane}
    (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖<1/64)
include hρ hη hg hsmall

theorem memLp_density (τ:ℝ) (hτ:τ∈Icc (0:ℝ) (η^2*T)) (p:ENNReal):
    MemLp (density hρ.le ε η g c τ) p volume := by
  have hm:=TranslatedRadialDensityPath.memLp hη
    (R:=fun τ:Icc (0:ℝ) (η^2*T)=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))))
    (continuous_radius hρ hη hg hsmall)
    (c:=fun τ:Icc (0:ℝ) (η^2*T)=>c ((τ:ℝ)/η^2)) ⟨τ,hτ⟩ p
  exact hm.const_mul ε

include hc in
theorem continuous_toLp_density {p:ENNReal} [Fact (1≤p)] (hp:p≠⊤):
    Continuous (fun τ:Icc (0:ℝ) (η^2*T)=>
      (memLp_density hρ hη hg hsmall (c:=c) (ε:=ε) τ τ.2 p).toLp (density hρ.le ε η g c τ)) := by
  have hcc:Continuous (fun τ:Icc (0:ℝ) (η^2*T)=>c ((τ:ℝ)/η^2)):=
    hc.comp_continuous (by fun_prop) (fun τ=>clock_mem hη τ.2)
  have hB:∀(τ:Icc (0:ℝ) (η^2*T)) θ,
      WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))) θ≤2:=
    fun τ θ=>(WienerRadiusGeometry.radius_bounds hρ.le _ (hsmall _ (clock_mem hη τ.2)).le θ).2
  have hh:=(TranslatedRadialDensityPath.continuous_toLp hη
    (R:=fun τ:Icc (0:ℝ) (η^2*T)=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))))
    (continuous_radius hρ hη hg hsmall) hcc hB hp).const_smul ε
  apply hh.congr
  intro τ
  exact (MemLp.toLp_const_smul ε _).symm

include hc in
theorem measurable_density:
    Measurable (fun p:Icc (0:ℝ) (η^2*T)×Plane=>density hρ.le ε η g c p.1 p.2) := by
  have hcc:Continuous (fun τ:Icc (0:ℝ) (η^2*T)=>c ((τ:ℝ)/η^2)):=
    hc.comp_continuous (by fun_prop) (fun τ=>clock_mem hη τ.2)
  exact (TranslatedRadialDensityPath.measurable_joint
    (R:=fun τ:Icc (0:ℝ) (η^2*T)=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))))
    (continuous_radius hρ hη hg hsmall) hcc).const_mul ε

theorem uniform_norm_bound (τ:ℝ) (hτ:τ∈Icc (0:ℝ) (η^2*T)):
    (eLpNorm (density hρ.le ε η g c τ) 1 volume).toReal+
      (eLpNorm (density hρ.le ε η g c τ) ⊤ volume).toReal≤
      |ε| *((1+η⁻¹^2)*(Real.pi⁻¹*((volume:Measure Plane) (Metric.closedBall 0 2)).toReal+Real.pi⁻¹)) := by
  have hB:∀(τ:Icc (0:ℝ) (η^2*T)) θ,
      WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))) θ≤2:=
    fun τ θ=>(WienerRadiusGeometry.radius_bounds hρ.le _ (hsmall _ (clock_mem hη τ.2)).le θ).2
  have hh:=TranslatedRadialDensityPath.norm_bounds hη
    (R:=fun τ:Icc (0:ℝ) (η^2*T)=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))))
    (continuous_radius hρ hη hg hsmall)
    (c:=fun τ:Icc (0:ℝ) (η^2*T)=>c ((τ:ℝ)/η^2)) hB ⟨τ,hτ⟩
  change (eLpNorm (ε • TranslatedRadialDensityPath.density η (c (τ/η^2))
    (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (τ/η^2))))) 1 volume).toReal+
    (eLpNorm (ε • TranslatedRadialDensityPath.density η (c (τ/η^2))
    (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (τ/η^2))))) ⊤ volume).toReal≤_
  rw [eLpNorm_const_smul,eLpNorm_const_smul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    toReal_enorm,Real.norm_eq_abs,←mul_add]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg ε)

theorem integral_density
    (hhigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
    (hreal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (τ:ℝ) (hτ:τ∈Icc (0:ℝ) (η^2*T)):
    (∫x:Plane,density hρ.le ε η g c τ x)=ε := by
  have hI:=TranslatedRadialDensityPath.integral_density hη
    (R:=fun τ:Icc (0:ℝ) (η^2*T)=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g ((τ:ℝ)/η^2))))
    (continuous_radius hρ hη hg hsmall)
    (c:=fun τ:Icc (0:ℝ) (η^2*T)=>c ((τ:ℝ)/η^2)) ⟨τ,hτ⟩
  have hUnit:=WienerAreaChartGeometry.unit_mass hρ.le (g (τ/η^2))
    (hsmall _ (clock_mem hη hτ)).le (hhigh _ (clock_mem hη hτ)) (hreal _ (clock_mem hη hτ))
  change (∫x:Plane,ε*TranslatedRadialDensityPath.density η (c (τ/η^2))
    (WienerRadialChart.radius hρ.le (coordinate hρ.le (g (τ/η^2)))) x)=ε
  rw [integral_const_mul,hI,hUnit.2,mul_one]

include hc in
theorem aestronglyMeasurable_density:
    AEStronglyMeasurable (Function.uncurry (density hρ.le ε η g c))
      (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) := by
  let F:Icc (0:ℝ) (η^2*T)×Plane→ℝ:=fun p=>density hρ.le ε η g c p.1 p.2
  have hm:Measurable F:=measurable_density hρ hη hg hc hsmall (ε:=ε)
  let C:Icc (0:ℝ) (η^2*T) ×ˢ (univ:Set Plane)→Icc (0:ℝ) (η^2*T)×Plane:=fun p=>
      ((⟨p.1.1,p.2.1⟩:Icc (0:ℝ) (η^2*T)),p.1.2)
  have hparam:Measurable C := by
    fun_prop
  have hm':Measurable (F ∘ C):=hm.comp hparam
  have hh:AEMeasurable (Function.uncurry (density hρ.le ε η g c))
      (((volume:Measure ℝ).prod (volume:Measure Plane)).restrict (Icc 0 (η^2*T) ×ˢ univ)):=
    aemeasurable_restrict_of_measurable_subtype
      (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
      (f:=Function.uncurry (density hρ.le ε η g c))
      (measurableSet_Icc.prod MeasurableSet.univ) hm'
  simpa only [←Measure.prod_restrict,Measure.restrict_univ] using hh.aestronglyMeasurable

include hc in
theorem regularFlow (hT:0<T) {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P):
    let ω:=density hρ.le ε η g c
    let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest P)
    let X:=IntervalContinuousFlow.forward (η^2*T) u
    let Y:=IntervalContinuousFlow.inverse (η^2*T) u
    Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
      (Continuous (fun p:Icc (0:ℝ) (η^2*T)×Plane=>X p.1 p.2) ∧
       Continuous (fun p:Icc (0:ℝ) (η^2*T)×Plane=>Y p.1 p.2)) ∧
      (∀x,ContDiff ℝ 1 (fun t=>X t x)) ∧
      (∀x,X 0 x=x) ∧
      ∀τ∈Icc (0:ℝ) (η^2*T),∀x,HasDerivAt (fun s=>X s x) (u τ (X τ x)) τ ∧
        Y τ (X τ x)=x ∧ X τ (Y τ x)=x := by
  let :Fact ((1:ENNReal)≤3):=⟨by norm_num⟩
  exact PrescribedExteriorRegularFlow.regularFlow (mul_pos (sq_pos_of_pos hη) hT) hP hcP
    (fun τ hτ=>memLp_density hρ hη hg hsmall τ hτ 1)
    (fun τ hτ=>memLp_density hρ hη hg hsmall τ hτ 3)
    (fun τ hτ=>memLp_density hρ hη hg hsmall τ hτ ⊤)
    (continuous_toLp_density hρ hη hg hc hsmall (by norm_num))
    (continuous_toLp_density hρ hη hg hc hsmall (by norm_num))
    (uniform_norm_bound hρ hη hg hsmall)

end Paths

theorem initial_density {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ)
    {g:ℝ→E} {c:ℝ→Plane} {b:Plane} (hg:g 0=0) (hc:c 0=b) (x:Plane):
    density hρ ε η g c 0 x=ε*DiskDensity.density η (x-b) := by
  have hR:WienerRadialChart.radius hρ (coordinate hρ (0:E))=
      FourierRadialConstraints.profile (0:ℤ→ℂ):=by
    change FourierRadialConstraints.profile (WienerAreaChartGeometry.radialCoefficients hρ (0:E))=_
    rw [WienerGalerkinDiskState.radial_zero hρ]
  have hDom:‖η⁻¹ • (x-b)‖<1 ↔ ‖x-b‖<η := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hη).le,inv_mul_lt_iff₀ hη,mul_one]
  simp only [density,zero_div,hg,hc,hR,TranslatedRadialDensityPath.density_eq,
    DiskExteriorMean.density_zero]
  congr 1
  by_cases hx:‖x-b‖<η
  · rw [DiskDensity.density_of_mem (η:=1) (x:=η⁻¹ • (x-b))
        (by simpa only [Metric.mem_ball,dist_zero_right] using hDom.mpr hx),
      DiskDensity.density_of_mem (η:=η) (x:=x-b)
        (by simpa only [Metric.mem_ball,dist_zero_right] using hx)]
    rw [one_pow,mul_one,mul_inv,inv_pow]
    ring
  · rw [DiskDensity.density_of_notMem (η:=1) (x:=η⁻¹ • (x-b))
        (by simpa only [Metric.mem_ball,dist_zero_right] using not_congr hDom |>.mpr hx),
      DiskDensity.density_of_notMem (η:=η) (x:=x-b)
        (by simpa only [Metric.mem_ball,dist_zero_right] using hx),mul_zero]

end EulerLean.Patch.WienerPhysicalDensityFlow
