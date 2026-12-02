/-
The literal full physical area-normal field has the actual source Fourier
array L(area r)+Narea(r)+Fexterior(r). All component sums and conjugate
realities are proved before reconstruction, Haar integration and recovery.
The coefficients are genuine canonical-patch/exterior values, with the
phase and circulation fixed by the preceding actual expansions.
This is fixed-shape calculus; matching the high projection with a time
jet and the contour transport theorem are separate obligations.
-/
import EulerLean.Patch.WienerPhysicalAreaRate

noncomputable section
namespace EulerLean.Patch.WienerPhysicalHighRate
open Set Filter Metric MeasureTheory Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerAreaChartGeometry WienerAreaChartRegularity WienerChartProfileConvergence
open FourierReconstruction FourierReconstructionProduct FourierAngularDerivative FourierRadialConstraints
open WienerConvolution WienerNormalRemainder WienerLogDifference
private local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle : Measure 𝕋)
local notation "E" => Space ℤ

def fullArray {ρ : ℝ} (hρ : 0≤ρ) (η ε : ℝ) (V : Plane→Plane) (b : Plane) (g : E) : ℤ→ℂ :=
  diagonal ε (areaCoefficients hρ g)+ChartAreaNormalRemainder.fullCoefficients hρ ε g+
    WienerSourceNormalRate.forcing hρ η V b g

theorem diagonal_reality (ε : ℝ) {F : ℤ→ℂ} (hr : ∀m,F (-m)=star (F m)) (m : ℤ) :
    diagonal ε F (-m)=star (diagonal ε F m) := by
  simp only [CircularMultiplier.diagonal,WienerSelfGalerkin.frequency_reality,hr,star_mul]
  ring

theorem area_reality {ρ : ℝ} (hρ : 0≤ρ) (g : E) (hg : ‖g‖≤1/64)
    (hr : WienerReality.reality g=g) (m : ℤ) :
    areaCoefficients hρ g (-m)=star (areaCoefficients hρ g m) := by
  have hf := (CircularLogSeriesVelocity.summability_of_weighted hρ (radial_first_order hρ g hg).1).1
  have hfr := radial_reality hρ g hg hr
  have hff := ChartAreaNormalRemainder.convolution_reality hf hf hfr hfr m
  rw [areaCoefficients_eq]
  change radialCoefficients hρ g (-m)+(1/2:ℂ)*convolution (radialCoefficients hρ g) (radialCoefficients hρ g) (-m)=
    star (radialCoefficients hρ g m+(1/2:ℂ)*convolution (radialCoefficients hρ g) (radialCoefficients hρ g) m)
  rw [hfr,hff]
  simp only [star_add,star_mul,star_div₀,star_one,star_ofNat]
  ring

theorem physical_coefficients {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    Summable (fun m=>weight ρ 1 m*‖fullArray hρ η ε V b g m‖) ∧
      Integrable (fun θ:𝕋=>(WienerPhysicalAreaRate.physical η ε V b (radialCoefficients hρ g) θ:ℂ)) Haar ∧
      ∀m:ℤ,fourierCoeff (fun θ:𝕋=>(WienerPhysicalAreaRate.physical η ε V b (radialCoefficients hρ g) θ:ℂ)) m=
        fullArray hρ η ε V b g m := by
  let f := radialCoefficients hρ g
  let D := diagonal ε (areaCoefficients hρ g)
  let N := ChartAreaNormalRemainder.fullCoefficients hρ ε g
  let F := WienerSourceNormalRate.forcing hρ η V b g
  have hD := (WienerSelfGalerkin.diagonal_weighted ρ ε (area_second_order hρ g hg hgl hg2).1).1
  have hN := (ChartAreaNormalRemainder.full_bound hρ ε g hg hgl hg2).1
  have hF := (RadialExteriorSeries.actual_source_bound hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR).2.1
  have hDn : Summable (fun m=>‖D m‖) := (CircularLogSeriesVelocity.summability_of_weighted hρ hD).1
  have hNn : Summable (fun m=>‖N m‖) := (CircularLogSeriesVelocity.summability_of_weighted hρ hN).1
  have hFn : Summable (fun m=>‖F m‖) := (CircularLogSeriesVelocity.summability_of_weighted hρ hF).1
  have hDN := (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hD hN).1
  have hJ := (weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) _ _ hDN hF).1
  have hDNn : Summable (fun m=>‖(D+N) m‖) := (CircularLogSeriesVelocity.summability_of_weighted hρ hDN).1
  have hJn : Summable (fun m=>‖fullArray hρ η ε V b g m‖) :=
    (CircularLogSeriesVelocity.summability_of_weighted hρ hJ).1
  have hFval : ∀θ:𝕋,reconstruct F θ=(RadialExteriorOperator.areaNormal η V b f θ:ℂ) :=
    RadialExteriorSeriesValue.chart_reconstruction hρ hρmax g hg hgl hgr hg2
      hS hV hdiv hcurl hR hball hA hη hηR
  have hFr (m:ℤ) : F (-m)=star (F m) := by
    apply RadialNormalRemainderReality.reality_of_real_reconstruction hFn
    intro θ
    rw [hFval]
    exact Complex.conj_ofReal _
  have hJr (m:ℤ) : fullArray hρ η ε V b g (-m)=star (fullArray hρ η ε V b g m) := by
    have hd : D (-m)=star (D m) := diagonal_reality ε (area_reality hρ g hg hgr) m
    have hn : N (-m)=star (N m) := ChartAreaNormalRemainder.full_reality hρ ε g hg hgl hg2 hgr m
    change D (-m)+N (-m)+F (-m)=star (D m+N m+F m)
    rw [hd,hn,hFr,star_add,star_add]
  have hf := radial_first_order hρ g hg
  have hplain := CircularLogSeriesVelocity.summability_of_weighted hρ hf.1
  have hsmall : (∑' m,‖f m‖)<1 := by
    have hb := Summable.tsum_le_tsum (fun m=>le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hρ 1 m)) hplain.1 hf.1
    exact (hb.trans hf.2.2).trans_lt (by norm_num)
  have hω : ((RadialDomain.domain (profile f)).indicator (fun _=>ε/Real.pi):Plane→ℝ)=
      fun y=>ε*RadialAreaCentroid.density (profile f) y := by
    funext y
    by_cases hy:y∈RadialDomain.domain (profile f) <;> simp [RadialAreaCentroid.density,hy,div_eq_mul_inv]
  have he : (reconstruct (fullArray hρ η ε V b g):𝕋→ℂ)=
      (fun θ:𝕋=>(WienerPhysicalAreaRate.physical η ε V b f θ:ℂ)) := by
    funext θ
    rw [← real_reconstruct hJn hJr θ]
    congr 1
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change (angular (D+N+F) t).re=_
    have hself := ChartAreaNormalRemainder.full_actual_value hρ ε g hg hgl hg2 hgr t
    rw [hω] at hself
    have hext := RadialExteriorOperator.physical_areaNormal hplain.1 hplain.2 hsmall η V b t
    have hFt := congrArg Complex.re (hFval (t:𝕋))
    simp only [Complex.ofReal_re] at hFt
    change (angular F t).re=_ at hFt
    rw [show angular (D+N+F) t=angular D t+angular N t+angular F t from by
      change reconstruct (_+_) (t:𝕋)=_
      rw [reconstruct_add hDNn hFn,reconstruct_add hDn hNn];rfl,
      WienerPhysicalAreaRate.physical_coe hplain.1 hplain.2]
    simp only [Complex.add_re,inner_sub_right,inner_add_right]
    dsimp only [D,N,f,RadialCanonicalFlux.velocity] at hself hFt hext ⊢
    simp only [inner_sub_right] at hext
    linear_combination -hself+hFt+hext
  refine ⟨hJ,?_,?_⟩
  · rw [←he]
    exact integrable_reconstruct hJn
  · intro m
    rw [←he,fourierCoeff_reconstruct hJn]

theorem area_coefficients_high {ρ : ℝ} (hρ : 0≤ρ) (g : E) (hg : ‖g‖≤1/64)
    (hgl : low g=0) {m : ℤ} (hm : 2≤|(m:ℝ)|) :
    areaCoefficients hρ g m=coefficients (weight ρ 1) g m := by
  have hml : m∉lowSet := (mem_high_iff m).mpr hm
  have hc := congrFun (coefficients_low (weight ρ 1) (WienerAreaChart.correction hρ g)) m
  rw [WienerAreaChart.correction_low,indicator_of_notMem hml] at hc
  have he := congrFun (area_coefficients_decomposition hρ g hg hgl) m
  simpa only [Pi.add_apply,hc,add_zero] using he

theorem high_array {ρ : ℝ} (hρ : 0≤ρ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (η ε : ℝ) (V : Plane→Plane) (b : Plane) (m : ℤ) :
    (if 2≤|(m:ℝ)| then fullArray hρ η ε V b g m else 0)=
      if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) g) m+
        ChartAreaNormalRemainder.reducedCoefficients hρ ε g m+
        WienerSourceNormalRate.forcing hρ η V b g m else 0 := by
  by_cases hm:2≤|(m:ℝ)|
  · have hml : m∈lowSetᶜ := (mem_high_iff m).mpr hm
    simp only [if_pos hm,fullArray,Pi.add_apply]
    rw [show diagonal ε (areaCoefficients hρ g) m=diagonal ε (coefficients (weight ρ 1) g) m by
      simp only [CircularMultiplier.diagonal,area_coefficients_high hρ g hg hgl hm]]
    rw [ChartAreaNormalRemainder.reducedCoefficients,ChartAreaNormalRemainder.highCoefficients,
      indicator_of_mem hml]
  · simp only [if_neg hm]

theorem source_high_rate {ρ : ℝ} (hρ : 0≤ρ) (hρmax : ρ≤1/4)
    (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0) (hgr : WienerReality.reality g=g)
    (hg2 : Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    {S : Set Plane} (hS : IsOpen S) {V : Plane→Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b : Plane} {R A η : ℝ} (hR : 0<R) (hball : closedBall b R⊆S)
    (hA : ∀x∈sphere b R,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) (ε : ℝ) :
    ∃k:E,coefficients (weight ρ 1) k=WienerSourceNormalRate.array hρ η ε V b g ∧
      WienerAreaTangentUniqueness.constraintDifferential hρ (radialState hρ g) k=0 ∧
      ∀m:ℤ,coefficients (weight ρ 1)
        (high (WienerAreaTangentUniqueness.areaDifferential hρ (radialState hρ g) k)) m=
        if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) g) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ ε g m+
          WienerSourceNormalRate.forcing hρ η V b g m else 0 := by
  obtain ⟨k,hk,hTang,_,hD⟩ := WienerPhysicalAreaRate.source_area_rate hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε
  have hCoeff := (physical_coefficients hρ hρmax g hg hgl hgr hg2
    hS hV hdiv hcurl hR hball hA hη hηR ε).2.2
  have he (m:ℤ) : coefficients (weight ρ 1)
      (WienerAreaTangentUniqueness.areaDifferential hρ (radialState hρ g) k) m=
        fullArray hρ η ε V b g m := (hD m).trans (hCoeff m)
  refine ⟨k,hk,hTang,?_⟩
  intro m
  rw [coefficients_high,he]
  exact high_array hρ g hg hgl η ε V b m

end EulerLean.Patch.WienerPhysicalHighRate
