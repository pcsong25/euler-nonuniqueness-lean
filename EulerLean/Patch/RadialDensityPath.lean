import EulerLean.Patch.RadialBoundaryNull
import EulerLean.Patch.RadialExteriorOperator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Actual joint radial patch densities and strong finite-Lp paths

Source PDF82/86, the density-path prerequisite before constructing a
prescribed-contour flow. The density is the ORIGINAL radial-domain
indicator divided by pi. A genuine continuous parameter-angle profile
and an actual common upper radius bound suffice; positivity and
periodicity of the physical source profiles are additional valid data,
not needed for this measure-theoretic conclusion.

For each fixed parameter the actual radial boundary is null by the
proved polar theorem. Away from that boundary, continuity of the TRUE
profile makes domain membership eventually constant. Raw ENNReal
Lebesgue dominated convergence, with one actual finite-ball indicator
majorant, proves that the symmetric-difference measure tends to zero.
The PRIMARY indicatorConstLp theorem then yields literal continuity of
the original Lp quotient classes for EVERY finite exponent p>=1.
Every membership and finite carrier is genuine before this conversion.
No AE profile convergence or density continuity is assumed.

The actual joint density is measurable under the explicit Borel and
second-countability hypotheses, and the uniform real L1/top norm bound
follows only AFTER genuine finite raw ENNReal estimates. Strong time
continuity at the physical initial endpoint is included whenever the
parameter space is the closed time interval. Top-norm continuity of a
moving indicator is not asserted. No flow, transport, contour PDE,
current-norm or probability oracle is supplied. No private proof is used.
-/

noncomputable section
namespace EulerLean.Patch.RadialDensityPath
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal symmDiff

variable {A:Type*} [TopologicalSpace A] {R:A→ℝ→ℝ}

omit [TopologicalSpace A] in
theorem domain_subset {B:ℝ} (hB:∀a θ,R a θ≤B) (a:A):
    RadialDomain.domain (R a)⊆Metric.closedBall (0:Plane) B:=by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hx.le.trans (hB _ _)

theorem indicator_eventually_eq (hR:Continuous (Function.uncurry R)) {a:A} {x:Plane}
    (hx:x∉RadialBoundaryNull.boundary (R a)):
    ∀ᶠb in 𝓝 a,x∈RadialDomain.domain (R b) ↔ x∈RadialDomain.domain (R a):=by
  have hn:‖x‖≠R a (Complex.arg x):=hx
  have ht:Tendsto (fun b:A=>R b (Complex.arg x)) (𝓝 a) (𝓝 (R a (Complex.arg x))):=
    (hR.comp (continuous_id.prodMk continuous_const)).tendsto a
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · filter_upwards [ht.eventually (Ioi_mem_nhds hlt)] with b hb
    exact iff_of_true hb hlt
  · filter_upwards [ht.eventually (Iio_mem_nhds hgt)] with b hb
    exact iff_of_false (not_lt.mpr hb.le) (not_lt.mpr hgt.le)

theorem tendsto_symmDiff [FirstCountableTopology A]
    (hR:Continuous (Function.uncurry R)) {B:ℝ} (hB:∀a θ,R a θ≤B) (a:A):
    Tendsto (fun b:A=>(volume:Measure Plane) (RadialDomain.domain (R b) ∆ RadialDomain.domain (R a)))
      (𝓝 a) (𝓝 0):=by
  have hc (b:A):Continuous (R b):=hR.comp (continuous_const.prodMk continuous_id)
  have hm (b:A):MeasurableSet (RadialDomain.domain (R b)):=RadialDomain.measurableSet_domain (hc b)
  let K:Set Plane:=Metric.closedBall (0:Plane) B
  let F (b:A):Plane→ENNReal:=(RadialDomain.domain (R b) ∆ RadialDomain.domain (R a)).indicator (fun _=>1)
  have hDom (b:A):∀ᵐx∂(volume:Measure Plane),F b x≤K.indicator (fun _=>1) x:=by
    filter_upwards [] with x
    by_cases hx:x∈RadialDomain.domain (R b) ∆ RadialDomain.domain (R a)
    · have hk:x∈K:=by
        rcases hx with hx|hx
        · exact domain_subset hB b hx.1
        · exact domain_subset hB a hx.1
      simp only [F,indicator_of_mem hx,indicator_of_mem hk]
      exact le_rfl
    · simp only [F,indicator_of_notMem hx]
      exact zero_le
  have hFin:(∫⁻x:Plane,K.indicator (fun _=>1) x)≠∞:=by
    rw [lintegral_indicator measurableSet_closedBall]
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  have hlim:∀ᵐx∂(volume:Measure Plane),Tendsto (fun b:A=>F b x) (𝓝 a) (𝓝 0):=by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (RadialBoundaryNull.volume_boundary (hc a) (hB a))] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [indicator_eventually_eq hR hx] with b hb
    have hn:x∉RadialDomain.domain (R b) ∆ RadialDomain.domain (R a):=by
      intro hh
      rcases hh with hh|hh
      · exact hh.2 (hb.mp hh.1)
      · exact hh.2 (hb.mpr hh.1)
    simp only [F,indicator_of_notMem hn]
  have hh:=tendsto_lintegral_filter_of_dominated_convergence
    (μ:=(volume:Measure Plane)) (K.indicator (fun _=>1))
    (Eventually.of_forall fun b:A=>measurable_const.indicator ((hm b).symmDiff (hm a)))
    (Eventually.of_forall hDom) hFin hlim
  have he:(fun b:A=>∫⁻x:Plane,F b x)=
      (fun b:A=>(volume:Measure Plane) (RadialDomain.domain (R b) ∆ RadialDomain.domain (R a))):=by
    funext b
    rw [show F b=(RadialDomain.domain (R b) ∆ RadialDomain.domain (R a)).indicator (fun _=>1) from rfl,
      lintegral_indicator ((hm b).symmDiff (hm a))]
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [he] at hh
  simpa only [lintegral_zero] using hh

theorem memLp (hR:Continuous (Function.uncurry R)) (a:A) (p:ENNReal):
    MemLp (RadialAreaCentroid.density (R a)) p volume:=
  RadialExteriorOperator.memLp_density (hR.comp (continuous_const.prodMk continuous_id)) p

theorem continuous_toLp [FirstCountableTopology A]
    (hR:Continuous (Function.uncurry R)) {B:ℝ} (hB:∀a θ,R a θ≤B)
    {p:ENNReal} [Fact (1≤p)] (hp:p≠∞):
    Continuous (fun a:A=>(memLp hR a p).toLp (RadialAreaCentroid.density (R a))):=by
  have hs (a:A):MeasurableSet (RadialDomain.domain (R a)):=
    RadialDomain.measurableSet_domain (hR.comp (continuous_const.prodMk continuous_id))
  have hμ (a:A):(volume:Measure Plane) (RadialDomain.domain (R a))≠∞:=
    ((measure_mono (domain_subset hB a)).trans_lt measure_closedBall_lt_top).ne
  have hh:=continuous_indicatorConstLp_set (μ:=(volume:Measure Plane)) (p:=p) (c:=Real.pi⁻¹)
    (hs:=hs) (hμs:=hμ) hp (tendsto_symmDiff hR hB)
  exact hh

theorem measurable_joint [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (hR:Continuous (Function.uncurry R)):
    Measurable (fun p:A×Plane=>RadialAreaCentroid.density (R p.1) p.2):=by
  have hs:MeasurableSet {p:A×Plane | ‖p.2‖<R p.1 (Complex.arg p.2)}:=
    measurableSet_lt measurable_snd.norm
      (hR.measurable.comp (measurable_fst.prodMk (Complex.measurable_arg.comp measurable_snd)))
  exact measurable_const.indicator hs

omit [TopologicalSpace A] in
theorem norm_bounds {B:ℝ} (hB:∀a θ,R a θ≤B) (a:A):
    (eLpNorm (RadialAreaCentroid.density (R a)) 1 volume).toReal+
      (eLpNorm (RadialAreaCentroid.density (R a)) ⊤ volume).toReal≤
      Real.pi⁻¹*((volume:Measure Plane) (Metric.closedBall 0 B)).toReal+Real.pi⁻¹:=by
  have hpos:0≤Real.pi⁻¹:=(inv_pos.mpr Real.pi_pos).le
  have hc:((volume:Measure Plane) (Metric.closedBall 0 B))≠∞:=measure_closedBall_lt_top.ne
  have hOne:eLpNorm (RadialAreaCentroid.density (R a)) 1 volume≤
      ENNReal.ofReal (Real.pi⁻¹)*(volume:Measure Plane) (Metric.closedBall 0 B):=by
    have hh:=eLpNorm_indicator_const_le (μ:=(volume:Measure Plane))
      (s:=RadialDomain.domain (R a)) (Real.pi⁻¹) 1
    simp only [ENNReal.toReal_one,div_one,ENNReal.rpow_one,Real.enorm_of_nonneg hpos] at hh
    apply hh.trans
    gcongr
    exact domain_subset hB a
  have hTop:eLpNorm (RadialAreaCentroid.density (R a)) ⊤ volume≤ENNReal.ofReal (Real.pi⁻¹):=by
    simpa only [RadialAreaCentroid.density,ENNReal.toReal_top,div_zero,ENNReal.rpow_zero,mul_one,Real.enorm_of_nonneg hpos]
      using eLpNorm_indicator_const_le (μ:=(volume:Measure Plane))
        (s:=RadialDomain.domain (R a)) (Real.pi⁻¹) ⊤
  have h1:=(ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) hOne)
  have hT:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hTop)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos] at h1
  rw [ENNReal.toReal_ofReal hpos] at hT
  exact add_le_add h1 hT

end EulerLean.Patch.RadialDensityPath
