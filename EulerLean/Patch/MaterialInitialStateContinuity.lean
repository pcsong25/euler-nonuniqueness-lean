/-
Actual positive corrected state continuity at the INITIAL FULL strip,
source PDF87. No analytic gap at time zero is assumed for the graph.
The retained finite-family moving sum/growth and the slower paper strip
first give genuine lower weighted sums and the vanishing norm excess.
The proved l1 finite-head theorem yields strong original-state continuity.
For the ORIGINAL material forcing, actual first-moment identity/physical
stream agreement and local exterior smoothness derive all closed forcing
coefficients and a true order1 sum at the SAME inclusive radius <=1/4.
Actual inverse gain gives order2 there; the genuine order-lowering tail
then gives strong moving inverse-state continuity without a radius gap.
Coefficient injectivity
identifies ofCoefficients(g+inverse f) with the sum of these actual states
BEFORE taking its norm, preserving cancellation in the initial Q value.
No graph ODE, supplied Q continuity, initial gap, material derivative,
energy law, global dissipation integrability or lifetime is asserted.
-/
import EulerLean.Patch.WienerInitialStateContinuity
import EulerLean.Patch.MovingHigherOrderWienerContinuity
import EulerLean.Patch.MaterialClosedDiskForcing

noncomputable section
namespace EulerLean.Patch.MaterialInitialStateContinuity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

theorem initial_continuity {ρ κ v w B η ε T:ℝ} (hT:0<T) (hη:0<η) (hε:ε^2=1)
    (hκ:κ≤1/4) (hv:0≤v) (hvw:v≤w) {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
    (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-v*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
    {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
    (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A:ℝ} (hR:0<R) (hηR:η≤R/4)
    (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A):
    (∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-w*s) 1 m*
      ‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖)) ∧
    ContinuousWithinAt (fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s))
      (Icc (0:ℝ) T) 0 ∧
    ∃Z:Icc (0:ℝ) T→E,
      (∀s:Icc (0:ℝ) T,coefficients (weight (κ-w*s) 1) (Z s)=MaterialCorrectedDynamics.state ρ η ε g V μ s ∧
        ‖Z s‖=wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)) ∧
      ContinuousAt Z ⟨0,le_rfl,hT.le⟩:=by
  let I:=Icc (0:ℝ) T
  let t₀:I:=⟨0,le_rfl,hT.le⟩
  let r:I→ℝ:=fun s=>κ-w*s
  have hw:0≤w:=hv.trans hvw
  have hLow (s:I):Summable (fun m=>weight (r s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
      wienerNorm (r s) 1 (coefficients (weight ρ 1) (g s))≤
        wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s:=by
    let H:E:=ofCoefficients (weight_pos (κ-v*s) 1) (coefficients (weight ρ 1) (g s)) (hRawSum s s.property)
    have hH:coefficients (weight (κ-v*s) 1) H=coefficients (weight ρ 1) (g s):=
      coefficients_ofCoefficients (weight_pos (κ-v*s) 1) _ _
    have hrs:r s≤κ-v*s:=by dsimp only [r];nlinarith only [hvw,s.property.1]
    let L:E:=radiusOperator hrs 1 H
    have hL:coefficients (weight (r s) 1) L=coefficients (weight ρ 1) (g s):=by
      rw [physical_coefficients_radiusOperator,hH]
    refine ⟨?_,?_⟩
    · simpa only [hL] using summable_coefficients (weight_pos (r s) 1) L
    · have hn:‖H‖=wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s)):=by rw [norm_eq_wienerNorm,hH]
      rw [←hL,←norm_eq_wienerNorm]
      exact (WienerChartRadiusCompatibility.norm_radius_le hrs H).trans (hn.le.trans (hRawBound s s.property))
  let G:I→E:=fun s=>ofCoefficients (weight_pos (r s) 1) (coefficients (weight ρ 1) (g s)) (hLow s).1
  have hG (s:I):coefficients (weight (r s) 1) (G s)=coefficients (weight ρ 1) (g s):=
    coefficients_ofCoefficients (weight_pos (r s) 1) _ _
  have hCoeff (m:ℤ):Continuous (fun s:I=>coefficients (weight ρ 1) (g s) m):=
    (coefficientCLM (weight ρ 1) m).continuous.comp hg.domRestrict
  have hr:Continuous r:=by dsimp only [r];fun_prop
  have hExcess:Tendsto (fun s:I=>B*(s:ℝ)) (𝓝 t₀) (𝓝 0):=by
    have hh:Continuous (fun s:I=>B*(s:ℝ)):=by fun_prop
    simpa only [t₀,mul_zero] using hh.tendsto t₀
  have hAtSum:Summable (fun m=>weight κ 1 m*‖coefficients (weight ρ 1) (g 0) m‖):=by
    simpa only [mul_zero,sub_zero] using hRawSum 0 ⟨le_rfl,hT.le⟩
  have hOriginal:=WienerInitialStateContinuity.moving_state_tendsto 1 (fun s:I=>(hLow s).1) hAtSum
    (by simpa only [r,t₀,mul_zero,sub_zero] using hr.tendsto t₀)
    (fun m=>by simpa only [t₀] using (hCoeff m).tendsto t₀) hExcess
    (Eventually.of_forall (fun s:I=>(hLow s).2))
  have hGC:ContinuousAt G t₀:=by
    simpa only [ContinuousAt,G,r,t₀,mul_zero,sub_zero] using hOriginal.1
  have hForce:=MaterialClosedDiskForcing.forcing_bound hT hη hc hMoment hPe he
    hU hV hDiv hCurl hR hηR hTube hA hκ
  have hForceC:=MaterialForcingAC.continuousOn_forcing hη hc hMoment hPe he
  have hInvSum (s:I):Summable (fun m=>weight κ 2 m*‖inverse ε (MaterialDiskForcingTime.forcing η V μ s) m‖):=
    (inverse_gain hε _ (hForce s s.property).1).2.1
  have hInvBound (s:I):wienerNorm κ 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
      16*DiskForcingCoefficients.boundConstant*A*η^2:=by
    have hh:=inverse_gain hε _ (hForce s s.property).1
    have hn:0≤wienerNorm κ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s)):=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos κ 1 m).le (norm_nonneg _))
    linarith only [hh.2.2,(hForce s s.property).2,hn]
  have hInvC (m:ℤ):Continuous (fun s:I=>inverse ε (MaterialDiskForcingTime.forcing η V μ s) m):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm,Set.domRestrict_apply] using ((hForceC m).domRestrict).div_const (frequency ε m)
    · simp only [inverse,if_neg hm]
      exact continuous_const
  have hle (s:I):r s≤κ:=by
    have hh:=mul_nonneg hw s.property.1
    dsimp only [r]
    linarith only [hh]
  obtain ⟨H,hHC,hH,_⟩:=MovingHigherOrderWienerContinuity.continuous_state 1
    hInvSum hInvBound hInvC hr hle
  let S:I→E:=fun s=>G s+H s
  have hS (s:I):coefficients (weight (r s) 1) (S s)=MaterialCorrectedDynamics.state ρ η ε g V μ s:=by
    rw [WeightedWienerAlgebra.coefficients_add,hG,(hH s).2.1]
    rfl
  have hSum (s:I):Summable (fun m=>weight (r s) 1 m*‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖):=by
    simpa only [hS] using summable_coefficients (weight_pos (r s) 1) (S s)
  let Z:I→E:=fun s=>ofCoefficients (weight_pos (r s) 1) (MaterialCorrectedDynamics.state ρ η ε g V μ s) (hSum s)
  have hZE (s:I):Z s=G s+H s:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos (r s) 1)
    rw [coefficients_ofCoefficients]
    exact (hS s).symm
  have hZC:ContinuousAt Z t₀:=by
    have heq:Z=fun s=>G s+H s:=funext hZE
    rw [heq]
    exact hGC.add hHC.continuousAt
  have hZ (s:I):coefficients (weight (r s) 1) (Z s)=MaterialCorrectedDynamics.state ρ η ε g V μ s:=
    coefficients_ofCoefficients (weight_pos (r s) 1) _ _
  have hNorm (s:I):‖Z s‖=wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s):=by
    rw [norm_eq_wienerNorm,hZ]
  refine ⟨fun s hs=>hSum ⟨s,hs⟩,?_,Z,fun s=>⟨hZ s,hNorm s⟩,hZC⟩
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show 0∈Icc (0:ℝ) T from ⟨le_rfl,hT.le⟩)).mpr
  have heq:(fun s:I=>‖Z s‖)=fun s:I=>wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s):=
    funext hNorm
  change ContinuousAt (fun s:I=>wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)) t₀
  rw [←heq]
  exact hZC.norm

end EulerLean.Patch.MaterialInitialStateContinuity
