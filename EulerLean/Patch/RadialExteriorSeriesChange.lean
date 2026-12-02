/-
Actual cutoff-independent exterior-minus-disk estimate, source PDF85--87.
The monomial differences have genuine weighted summability and growth
(n+2)^2*(3/2)^n times the SAME high graph's second-order norm. A primary
polynomial-geometric series constructs one positive universal constant.
Absolute row summability is proved before subtracting the two literal
infinite forcing series. The actual local Cauchy coefficient bound and
actual Fourier reconstruction then identify the original finite exterior
operator difference, followed by its contractive symmetric projection.

Thus the actual E(g), defined by subtracting the disk value from the
original exteriorField, is bounded by C*A*eta^2*||g||_2 uniformly in cutoff.
Only the first-order small graph bound is assumed. No assigned exterior
forcing, mean, second-order smallness, time derivative or evolution bound
is an input. The dynamic fast-forcing argument remains separate.
-/
import EulerLean.Patch.RadialExteriorMonomialChange
import EulerLean.Patch.WienerDiskForcingIdentity

noncomputable section
namespace EulerLean.Patch.RadialExteriorSeriesChange
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerNormalRemainder
open WienerProjections WienerLogSeries WienerLogDifference RadialExteriorMonomial RadialExteriorMonomialBounds
open RadialExteriorSeries WienerFiniteHighBand WienerCoupledGalerkin FourierReconstruction
private local instance twoPiPositive:Fact (0<2*Real.pi):=⟨Real.two_pi_pos⟩
local notation "𝕋"=>AddCircle (2*Real.pi)

def changeWeight (n:ℕ):ℝ:=66*((n:ℝ)+2)^2*(3/4:ℝ)^n

theorem changeWeight_nonneg (n:ℕ):0≤changeWeight n:=by unfold changeWeight; positivity

theorem changeWeight_summable:Summable changeWeight:=by
  have hr:‖(3/4:ℝ)‖<1:=by norm_num
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1:Summable (fun n:ℕ=>(n:ℝ)*(3/4:ℝ)^n):=by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0:=summable_geometric_of_norm_lt_one hr
  convert! ((h2.add (h1.mul_left 4)).add (h0.mul_left 4)).mul_left 66 using 1
  funext n
  dsimp only [changeWeight]
  ring

def boundConstant:ℝ:=1+∑'n,changeWeight n

theorem boundConstant_pos:0<boundConstant:=by
  have hh:0≤∑'n,changeWeight n:=tsum_nonneg changeWeight_nonneg
  unfold boundConstant
  linarith only [hh]

theorem changeWeight_le (n:ℕ):changeWeight n≤boundConstant:=by
  exact (changeWeight_summable.le_tsum n (fun m _=>changeWeight_nonneg m)).trans
    (by unfold boundConstant; linarith)

theorem majorant_identity (n:ℕ) (c:ℂ) (D:ℝ):
    66*((n:ℝ)+2)^2*(3/2:ℝ)^n*‖c‖*D=changeWeight n*((2:ℝ)^n*‖c‖)*D:=by
  have hp:(3/2:ℝ)^n=(3/4:ℝ)^n*(2:ℝ)^n:=by rw [←mul_pow]; norm_num
  rw [hp]
  dsimp only [changeWeight]
  ring

theorem chart_series_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (c:ℕ→ℂ) (hc:Summable (fun n=>(2:ℝ)^(n+1)*‖c (n+1)‖)):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    (∀m,Summable (fun n=>‖(normalCoefficients (c (n+1)) f (n+1)-normalCoefficients (c (n+1)) 0 (n+1)) m‖)) ∧
    Summable (fun m=>weight ρ 1 m*‖(forcingCoefficients c f-forcingCoefficients c 0) m‖) ∧
    wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c 0)≤
      boundConstant*(∑'n,(2:ℝ)^(n+1)*‖c (n+1)‖)*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  dsimp only
  let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
  let D:=wienerNorm ρ 2 (coefficients (weight ρ 1) g)
  let F (n:ℕ):ℤ→ℂ:=normalCoefficients (c (n+1)) f (n+1)-normalCoefficients (c (n+1)) 0 (n+1)
  let b (n:ℕ):ℝ:=(boundConstant*D)*((2:ℝ)^(n+1)*‖c (n+1)‖)
  have hD:0≤D:=wienerNorm_nonneg _ _ _
  have hF (n:ℕ):=RadialExteriorMonomialChange.chart_normal_change hρ0 hρ g hg hgl hgr hg2 (c (n+1)) (Nat.succ_pos n)
  have hb:Summable b:=hc.mul_left _
  have hbound (n:ℕ):wienerNorm ρ 1 (F n)≤b n:=by
    have he:=majorant_identity (n+1) (c (n+1)) D
    have hs:=mul_le_mul_of_nonneg_right (changeWeight_le (n+1))
      (by positivity : 0≤((2:ℝ)^(n+1)*‖c (n+1)‖)*D)
    apply (hF n).2.trans
    rw [he]
    calc
      _ = changeWeight (n+1)*(((2:ℝ)^(n+1)*‖c (n+1)‖)*D):=by ring
      _ ≤ boundConstant*(((2:ℝ)^(n+1)*‖c (n+1)‖)*D):=hs
      _ = _:=by dsimp only [b]; ring
  have hnorm:Summable (fun n=>wienerNorm ρ 1 (F n)):=
    hb.of_nonneg_of_le (fun _=>wienerNorm_nonneg _ _ _) hbound
  have hrows (m:ℤ):Summable (fun n=>‖F n m‖):=by
    apply hnorm.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    have hw:=(hF n).1.le_tsum m (fun j _=>mul_nonneg (weight_pos ρ 1 j).le (norm_nonneg _))
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ0 1 m)).trans hw
  have hActual:=RadialExteriorSeries.chart_series_bound hρ0 hρ g hg hgl hgr hg2 c hc
  have hzero:coefficients (weight ρ 1) (0:Space ℤ)=0:=by
    funext m
    exact (coefficientCLM (weight ρ 1) m).map_zero
  have hZero:=RadialExteriorSeries.chart_series_bound hρ0 hρ (0:Space ℤ) (by norm_num)
    (by rw [map_zero]) WienerReality.realLinear.map_zero
    (by rw [hzero]; simp only [Pi.zero_apply,norm_zero,mul_zero,summable_zero]) c hc
  rw [WienerGalerkinDiskState.radial_zero hρ0] at hZero
  obtain ⟨G,hG,hGn,hGe⟩:=coefficient_series (weight ρ 1) (weight_pos ρ 1) F (fun n=>(hF n).1) b hb hbound
  have heq:G=forcingCoefficients c f-forcingCoefficients c 0:=by
    funext m
    rw [(hGe m).2]
    exact (hActual.1 m).of_norm.tsum_sub (hZero.1 m).of_norm
  rw [heq] at hG hGn
  refine ⟨hrows,hG,?_⟩
  change wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c 0)≤∑'n,b n at hGn
  have he:(∑'n,b n)=(boundConstant*D)*(∑'n,(2:ℝ)^(n+1)*‖c (n+1)‖):=hc.tsum_mul_left _
  exact hGn.trans_eq (he.trans (by ring))


theorem actual_source_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let c:=ExteriorTaylorCoefficients.normalizedCoefficient η V b
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    Summable (fun m=>weight ρ 1 m*‖(forcingCoefficients c f-forcingCoefficients c 0) m‖) ∧
    wienerNorm ρ 1 (forcingCoefficients c f-forcingCoefficients c 0)≤
      (4*boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  dsimp only
  have hC:=ExteriorTaylorCoefficients.normalized_coefficient_sum hS hV hdiv hcurl hR hball hA hη hηR
  have hs:=chart_series_change hρ0 hρ g hg hgl hgr hg2 _ hC.1
  refine ⟨hs.2.1,hs.2.2.trans ?_⟩
  have hh:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC.2 boundConstant_pos.le)
    (wienerNorm_nonneg ρ 2 (coefficients (weight ρ 1) g))
  exact hh.trans_eq (by ring)


theorem actual_fourier_change {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4)
    (g:Space ℤ) (hg:‖g‖≤1/64) (hgl:low g=0) (hgr:WienerReality.reality g=g)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    let f:=WienerAreaChartGeometry.radialCoefficients hρ0 g
    let E:=fourierCoeff (fun θ:𝕋=>(RadialExteriorOperator.areaNormal η V b f θ:ℂ))-
      fourierCoeff (fun θ:𝕋=>(DiskExteriorForcing.normal η V b θ:ℂ))
    Summable (fun m=>weight ρ 1 m*‖E m‖) ∧
    wienerNorm ρ 1 E≤(4*boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  dsimp only
  have he:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR)
  have hzero:coefficients (weight ρ 1) (0:Space ℤ)=0:=by
    funext m
    exact (coefficientCLM (weight ρ 1) m).map_zero
  have he0:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ (0:Space ℤ)
    (by norm_num) (by rw [map_zero]) WienerReality.realLinear.map_zero
    (by rw [hzero]; simp only [Pi.zero_apply,norm_zero,mul_zero,summable_zero])
    hS hV hdiv hcurl hR hball hA hη hηR)
  rw [WienerGalerkinDiskState.radial_zero hρ0] at he0
  simp only [WienerDiskForcingIdentity.areaNormal_zero] at he0
  rw [he,he0]
  exact actual_source_change hρ0 hρ g hg hgl hgr hg2 hS hV hdiv hcurl hR hball hA hη hηR

theorem exteriorChange_bound {ρ:ℝ} (hρ0:0≤ρ) (hρ:ρ≤1/4) (N:ℕ) (g:Space ℤ)
    (hg:‖g‖≤1/64) (hgr:WienerReality.reality g=g)
    {S:Set Plane} (hS:IsOpen S) {V:Plane→Plane} (hV:DifferentiableOn ℝ V S)
    (hdiv:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b:Plane} {R A η:ℝ} (hR:0<R) (hball:Metric.closedBall b R⊆S)
    (hA:∀x∈Metric.sphere b R,‖fderiv ℝ V x‖≤A) (hη:0<η) (hηR:η≤R/4):
    ‖WienerDiskForcingIdentity.exteriorChange hρ0 η V N b g‖≤
      (4*boundConstant)*A*η^2*wienerNorm ρ 2 (coefficients (weight ρ 1) (projection N g)) := by
  have hPg:=(norm_projection_le N g).trans hg
  have hPr:WienerReality.reality (projection N g)=projection N g:=by rw [projection_reflection,hgr]
  have hG:=projection_gain ρ N g
  have hs:=actual_source_change hρ0 hρ (projection N g) hPg (projection_low N g) hPr hG.1
    hS hV hdiv hcurl hR hball hA hη hηR
  have he:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ (projection N g) hPg
    (projection_low N g) hPr hG.1 hS hV hdiv hcurl hR hball hA hη hηR)
  have hzero:coefficients (weight ρ 1) (0:Space ℤ)=0:=by
    funext m
    exact (coefficientCLM (weight ρ 1) m).map_zero
  have he0:=funext (RadialExteriorSeriesValue.actual_fourier_coefficients hρ0 hρ (0:Space ℤ)
    (by norm_num) (by rw [map_zero]) WienerReality.realLinear.map_zero
    (by rw [hzero]; simp only [Pi.zero_apply,norm_zero,mul_zero,summable_zero])
    hS hV hdiv hcurl hR hball hA hη hηR)
  rw [WienerGalerkinDiskState.radial_zero hρ0] at he0
  rw [WienerDiskForcingIdentity.exteriorChange,norm_eq_wienerNorm ρ 1,
    WienerTimeFourierLimit.coefficients_sub,coefficients_exteriorField,coefficients_exteriorField]
  simp only [exteriorCoefficients,graph,map_zero,WienerGalerkinDiskState.radial_zero hρ0]
  rw [he,he0,←truncate_sub]
  exact (truncate_weighted ρ 1 N hs.1).trans hs.2

end EulerLean.Patch.RadialExteriorSeriesChange
