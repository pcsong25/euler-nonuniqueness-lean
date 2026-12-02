import EulerLean.Patch.WienerAvailableRadiusState
import EulerLean.Patch.WienerAreaChartAnalytic
import EulerLean.Patch.WienerJointRadius

/-!
# Closed physical profiles from actual strong L1 limits

Source PDF86--87, the endpoint restart prerequisite. A bounded family at
one available strip is genuinely compact after restriction to a smaller
strip. Finite sums recover summability and the original available-strip
bound BEFORE constructing the endpoint state there. The same selected
subsequence has actual physical density convergence in every finite Lp,
from joint chart/profile continuity and the certified radial DCT.

A genuine strong L1 limit of the original densities identifies its AE
class with that endpoint profile at the SAME limiting center. The last
adapter permits varying larger available strips and proves physical
profile equality before restricting them. No larger-strip path continuity,
analytic limit, carrier, prescribed endpoint profile or continuation is
assumed.
-/

noncomputable section
namespace EulerLean.Patch.WienerClosedProfile
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open WienerAreaChartGeometry WienerSlowPhysicalEvolution
open scoped Topology
local notation "E"=>Space ℤ

/-- The actual physical radial density class, after genuine membership. -/
def densityClass {ρ η:ℝ} (hρ:0≤ρ) (hη:0<η) (p:ENNReal) (b:Plane) (g:E) (hg:‖g‖≤1/64):
    Lp ℝ p (volume:Measure Plane):=
  ((initialDensity_properties hρ hη b g hg).1 p).toLp (initialDensity hρ η b g)

/-- Strong chart and center convergence give true physical finite-Lp convergence. -/
theorem tendsto_density {ρ η:ℝ} (hρ:0<ρ) (hη:0<η) {p:ENNReal} [Fact (1≤p)] (hp:p≠⊤)
    {g:ℕ→E} {G:E} {b:ℕ→Plane} {c:Plane}
    (hgn:∀n,‖g n‖≤1/1024) (hG:‖G‖≤1/1024)
    (hg:Tendsto g atTop (𝓝 G)) (hb:Tendsto b atTop (𝓝 c)):
    Tendsto (fun n=>densityClass hρ.le hη p (b n) (g n) ((hgn n).trans (by norm_num))) atTop
      (𝓝 (densityClass hρ.le hη p c G (hG.trans (by norm_num)))):=by
  let A:=Metric.closedBall (0:E) (1/1024:ℝ) × Plane
  let st:A→E:=fun a=>a.1
  let R:A→ℝ→ℝ:=fun a θ=>WienerRadialChart.radius hρ.le (coordinate hρ.le (st a)) θ
  have hst:Continuous st:=continuous_subtype_val.comp continuous_fst
  have hsmall (a:A):‖st a‖<1/64:=
    (mem_closedBall_zero_iff.mp a.1.property).trans_lt (by norm_num)
  have hState:Continuous (fun a:A=>WienerChartProfileConvergence.radialState hρ.le (st a)):=by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact (WienerAreaChartAnalytic.contDiffAt_radialState hρ.le (st a) (hsmall a)).continuousAt.comp hst.continuousAt
  have hR:Continuous (Function.uncurry R):=by
    have hPair:Continuous (fun p:A×ℝ=>(WienerChartProfileConvergence.radialState hρ.le (st p.1),p.2)):=
      (hState.comp continuous_fst).prodMk continuous_snd
    have hEval:=(WienerJointAngularEvaluation.contDiff_joint hρ).continuous.comp hPair
    have hh:=(continuous_const:Continuous (fun _:A×ℝ=>(1:ℝ))).add (Complex.continuous_re.comp hEval)
    apply hh.congr
    intro a
    exact WienerJointRadius.radius_eq_reconstruction hρ.le (st a.1) a.2
  have hBound (a:A) (θ:ℝ):R a θ≤2:=
    (WienerRadiusGeometry.radius_bounds hρ.le (st a) (hsmall a).le θ).2
  have hClass:=TranslatedRadialDensityPath.continuous_toLp hη hR (c:=Prod.snd) continuous_snd hBound hp
  let an:ℕ→A:=fun n=>(⟨g n,mem_closedBall_zero_iff.mpr (hgn n)⟩,b n)
  let a:A:=(⟨G,mem_closedBall_zero_iff.mpr hG⟩,c)
  have hgnSub:Tendsto (fun n=>(⟨g n,mem_closedBall_zero_iff.mpr (hgn n)⟩:
      Metric.closedBall (0:E) (1/1024:ℝ))) atTop (𝓝 a.1):=
    tendsto_subtype_rng.mpr hg
  have hAn:Tendsto an atTop (𝓝 a):=by
    rw [nhds_prod_eq]
    exact hgnSub.prodMk hb
  simpa only [densityClass,initialDensity,R,st,an,a,Function.comp_def] using (hClass.tendsto a).comp hAn

/-- The original L1 limit is an actual profile at the original available
strip, with the same real/high constraints and norm bound. -/
theorem exists_profile {ρ κ η M:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    {b:ℕ→Plane} {c:Plane} (hb:Tendsto b atTop (𝓝 c))
    {μ:ℕ→Plane→ℝ} {ν:Plane→ℝ} (hμ1:∀n,MemLp (μ n) 1 volume) (hν1:MemLp ν 1 volume)
    (hμ:∀n,μ n=ᵐ[volume] initialDensity (hρ.trans hrk).le η (b n) (g n))
    (hL:Tendsto (fun n=>(hμ1 n).toLp (μ n)) atTop (𝓝 (hν1.toLp ν))):
    ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
      ν=ᵐ[volume] initialDensity (hρ.trans hrk).le η c G ∧
      ∃φ:ℕ→ℕ,StrictMono φ ∧
        Tendsto (fun n=>WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n))) atTop
          (𝓝 (WienerRadiusRestriction.radiusOperator hrk.le 1 G)):=by
  obtain ⟨z,φ,hφ,hz⟩:=WienerRadiusCompact.exists_convergent_subsequence hrk 1 g hNorm
  have hN (n:ℕ):‖WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n))‖≤M:=
    (WienerChartRadiusCompatibility.norm_radius_le hrk.le _).trans (hNorm (φ n))
  have hNz:‖z‖≤M:=le_of_tendsto hz.norm (Eventually.of_forall hN)
  have hRealz:WienerReality.reality z=z:=by
    have ht:=(WienerReality.isometry_reality.continuous.tendsto z).comp hz
    have he (n:ℕ):WienerReality.reality (WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n)))=
        WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n)):=
      WienerChartRadiusCompatibility.preserves_reality hrk.le _ (hReal (φ n))
    have ht':Tendsto (fun n=>WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n))) atTop
        (𝓝 (WienerReality.reality z)):=ht.congr' (Eventually.of_forall he)
    exact tendsto_nhds_unique ht' hz
  have hHighz:WienerProjections.low z=0:=by
    have ht:=(WienerProjections.low.continuous.tendsto z).comp hz
    have he (n:ℕ):WienerProjections.low (WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n)))=0:=
      WienerChartRadiusCompatibility.preserves_high hrk.le _ (hHigh (φ n))
    have ht':Tendsto (fun _:ℕ=>(0:E)) atTop (𝓝 (WienerProjections.low z)):=
      ht.congr' (Eventually.of_forall he)
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  have hCoeff (m:ℤ):Tendsto (fun n=>coefficients (CircularMultiplier.weight κ 1) (g (φ n)) m) atTop
      (𝓝 (coefficients (CircularMultiplier.weight ρ 1) z m)):=by
    have hh:=((coefficientCLM (CircularMultiplier.weight ρ 1) m).continuous.tendsto z).comp hz
    change Tendsto (fun n=>coefficients (CircularMultiplier.weight ρ 1)
      (WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n))) m) atTop
      (𝓝 (coefficients (CircularMultiplier.weight ρ 1) z m)) at hh
    simpa only [WienerRadiusRestriction.physical_coefficients_radiusOperator] using hh
  have hSum:=WienerUniformRadiusLimit.bounded_coefficient_limit 1 (fun n=>hNorm (φ n)) hCoeff
  obtain ⟨G,hGc,hGd,hGn,hGr,hGh,hGμ⟩:=WienerAvailableRadiusState.exists_state hρ.le hrk.le z
    hRealz hHighz hSum.1 hSum.2 (hM.trans (by norm_num))
  let:Fact ((1:ENNReal)≤1):=⟨le_rfl⟩
  have hd:=tendsto_density hρ hη (p:=1) (by norm_num)
    (fun n=>(hN n).trans hM) (hNz.trans hM) hz (hb.comp hφ.tendsto_atTop)
  have he (n:ℕ):densityClass hρ.le hη 1 (b (φ n))
      (WienerRadiusRestriction.radiusOperator hrk.le 1 (g (φ n)))
      ((hN n).trans (hM.trans (by norm_num)))=(hμ1 (φ n)).toLp (μ (φ n)):=by
    unfold densityClass
    apply MemLp.toLp_congr
    have hD:=initialDensity_radius hρ.le (hρ.trans hrk).le hrk.le η (b (φ n)) (g (φ n))
      ((hNorm (φ n)).trans (hM.trans (by norm_num)))
    filter_upwards [hμ (φ n)] with x hx
    rw [hD]
    exact hx.symm
  have hd':Tendsto (fun n=>(hμ1 (φ n)).toLp (μ (φ n))) atTop
      (𝓝 (densityClass hρ.le hη 1 c z (hNz.trans (hM.trans (by norm_num))))):=
    hd.congr' (Eventually.of_forall he)
  have hEq:=tendsto_nhds_unique (hL.comp hφ.tendsto_atTop) hd'
  have hAE:ν=ᵐ[volume] initialDensity hρ.le η c z:=
    (MemLp.toLp_eq_toLp_iff hν1 ((initialDensity_properties hρ.le hη c z
      (hNz.trans (hM.trans (by norm_num)))).1 1)).mp hEq
  refine ⟨G,hGn,hGr,hGh,?_,φ,hφ,?_⟩
  · rw [hGμ η c]
    exact hAE
  · simpa only [hGd] using hz

/-- Larger available strips may vary; their true restrictions preserve
the original density before endpoint compactness is used. -/
theorem exists_profile_of_strips {ρ κ η M:ℝ} (hρ:0<ρ) (hrk:ρ<κ) (hη:0<η) (hM:M≤1/1024)
    {κn:ℕ→ℝ} (hκn:∀n,κ≤κn n) (g:ℕ→E) (hNorm:∀n,‖g n‖≤M)
    (hReal:∀n,WienerReality.reality (g n)=g n) (hHigh:∀n,WienerProjections.low (g n)=0)
    {b:ℕ→Plane} {c:Plane} (hb:Tendsto b atTop (𝓝 c))
    {μ:ℕ→Plane→ℝ} {ν:Plane→ℝ} (hμ1:∀n,MemLp (μ n) 1 volume) (hν1:MemLp ν 1 volume)
    (hμ:∀n,μ n=ᵐ[volume] initialDensity ((hρ.trans hrk).le.trans (hκn n)) η (b n) (g n))
    (hL:Tendsto (fun n=>(hμ1 n).toLp (μ n)) atTop (𝓝 (hν1.toLp ν))):
    ∃G:E,‖G‖≤M ∧ WienerReality.reality G=G ∧ WienerProjections.low G=0 ∧
      ν=ᵐ[volume] initialDensity (hρ.trans hrk).le η c G:=by
  let F:ℕ→E:=fun n=>WienerRadiusRestriction.radiusOperator (hκn n) 1 (g n)
  have hF (n:ℕ):‖F n‖≤M:=(WienerChartRadiusCompatibility.norm_radius_le (hκn n) _).trans (hNorm n)
  have hFR (n:ℕ):WienerReality.reality (F n)=F n:=
    WienerChartRadiusCompatibility.preserves_reality (hκn n) _ (hReal n)
  have hFH (n:ℕ):WienerProjections.low (F n)=0:=
    WienerChartRadiusCompatibility.preserves_high (hκn n) _ (hHigh n)
  have hμF (n:ℕ):μ n=ᵐ[volume] initialDensity (hρ.trans hrk).le η (b n) (F n):=by
    have hd:=initialDensity_radius (hρ.trans hrk).le ((hρ.trans hrk).le.trans (hκn n))
      (hκn n) η (b n) (g n) ((hNorm n).trans (hM.trans (by norm_num)))
    filter_upwards [hμ n] with x hx
    change μ n x=initialDensity (hρ.trans hrk).le η (b n)
      (WienerRadiusRestriction.radiusOperator (hκn n) 1 (g n)) x
    rw [hd]
    exact hx
  obtain ⟨G,hGn,hGr,hGh,hGμ,_⟩:=exists_profile hρ hrk hη hM F hF hFR hFH hb hμ1 hν1 hμF hL
  exact ⟨G,hGn,hGr,hGh,hGμ⟩

end EulerLean.Patch.WienerClosedProfile
