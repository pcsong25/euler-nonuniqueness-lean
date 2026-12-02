import EulerLean.Euler.TaggedMomentContinuity
import EulerLean.Euler.TaggedVelocityContinuity
import EulerLean.Patch.InitialClusterEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual interior centroid dynamics of a material disk tag

Source PDF67–68, the true derivative step of Corollary6.6. The tag is
transported by the SAME stored RLF as an actual bounded-data Euler
vorticity. No tag joint-measurability, centroid AC, centroid derivative or
moment equation is an input. The genuine canonical representative has
classical ALL-label trajectories with actual ODE jets and a conserved
norm speed bound; the initial translated disk is an actual compact L1 datum.

PRIMARY dominated differentiation of the label integral proves its true
interior derivative, including derivative-integrand integrability. The
actual MP change of variables and exact SAME-flow tag transport identify
both the label moment and rate with the ORIGINAL current centroid and
literal velocity average. All weighted integrabilities are derived BEFORE
exchange or change of variables. The original tag and velocity null-set
values are retained through true per-time AE congruence.

A companion derives continuity of that literal rate from genuine finite
L1 tag and L-infinity velocity paths. It requires only an actual initial
L1 tag datum. Endpoint differentiability or a global C1 extension of the
centroid is not asserted here. True every-time FTC, endpoint C1 packaging
and transverse crossing continuity remain separate obligations; this is
not the full named Corollary6.6.
-/

noncomputable section
namespace EulerLean.Euler.TaggedCentroidDynamics
open Set Filter MeasureTheory Compactness Metric
open scoped Topology ENNReal

lemma integral_weighted_transport {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X:Plane→Plane} (hMP:MeasurePreserving X (volume:Measure Plane) volume)
    {a a₀:Plane→ℝ} (ht:∀ᵐx∂(volume:Measure Plane),a (X x)=a₀ x)
    {φ:Plane→E} (hi:Integrable (fun x↦a x • φ x) volume) :
    (∫x,a x • φ x)=∫x,a₀ x • φ (X x) := by
  calc
    _ = ∫x,a (X x) • φ (X x) := by
      have hm : AEStronglyMeasurable (fun x↦a x • φ x) (Measure.map X (volume:Measure Plane)) := by
        simpa only [hMP.map_eq] using hi.aestronglyMeasurable
      simpa only [hMP.map_eq] using integral_map hMP.measurable.aemeasurable hm
    _ = _ := integral_congr_ae (ht.mono fun x hx↦by change a (X x) • φ (X x)=_; rw [hx])

theorem centroid_hasDerivAt {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {η:ℝ} (hη:0<η) (c:Plane)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow) :
    ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun s↦∫x,μ s x • x) (∫x,μ t x • e.velocity t x) t := by
  let d := Patch.TranslatedDiskLp.density η c
  let X := CanonicalRegularFlow.forward e.vorticity
  let V := fun s↦canonicalVelocity (e.vorticity s)
  let K := (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ ⊤ volume).toReal
  let U := (2*Real.pi+1)*K
  have hK : 0≤K := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hU : 0≤U := by dsimp only [U]; positivity
  have h3 : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq e.vorticity_lp
  have hn := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hflow := EvolutionCanonicalFlow.regularLagrangianFlow e h1 hTop h3
  have he := EvolutionCanonicalFlow.flow_eq_canonical_forward e h1 hTop h3
  have htag : Flow.ExactTransport μ d X := by
    intro s hs
    filter_upwards [ht s hs,he] with a ha hea
    change μ s (CanonicalRegularFlow.forward e.vorticity s a)=d a
    rw [←hea s hs]
    exact ha
  have hXj := (continuous_canonical_forward_inverse e.vorticity_l1 h3
    (fun s hs↦(hn s hs).1) (fun s hs↦(hn s hs).2.le)).1
  have hX (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : Continuous (X s) :=
    hXj.comp (show Continuous (fun x:Plane↦((⟨s,hs⟩:Icc (0:ℝ) 1),x)) by fun_prop)
  have hVj := continuousOn_canonicalVelocity_spacetime e.vorticity_l1 h3 (fun s hs↦(hn s hs).1)
  have hV (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : Continuous (V s) :=
    hVj.comp_continuous (show Continuous (fun x:Plane↦(s,x)) by fun_prop) (fun x↦⟨hs,mem_univ _⟩)
  have hspeed (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (x:Plane) : ‖V s x‖≤U :=
    norm_canonicalVelocity_le_uniform_one_top (e.vorticity_l1.memLp s hs) (hn s hs).1 (hn s hs).2.le x
  have hprops := canonicalTwoTimeFlow_properties e.vorticity_l1 h3
    (fun s hs↦(hn s hs).1) (fun s hs↦(hn s hs).2.le)
  have hdM : StronglyMeasurable d :=
    ((Patch.DiskDensity.measurable_density η).comp (measurable_id.add measurable_const)).stronglyMeasurable
  have hdI : Integrable d volume := memLp_one_iff_integrable.mp (Patch.TranslatedDiskLp.memLp η c 1)
  have hμ1 (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : MemLp (μ s) 1 volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time e.regularLagrangianFlow ht
      (Patch.TranslatedDiskLp.memLp η c 1) s hs).1
  have hcarrier := TaggedMomentContinuity.disk_tag_carrier hq e h1 hTop (le_refl K) (le_refl ‖c‖) ht
  have hR : 0≤‖c‖+η+U := by positivity
  have hB (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : Integrable (fun x↦μ s x • x) volume := by
    apply TaggedMomentContinuity.integrable_weighted (hμ1 s hs) (hcarrier s hs) continuous_id hR
    intro x hx
    exact mem_closedBall_zero_iff.mp hx
  have hBI (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : Integrable (fun a↦d a • X s a) volume := by
    simpa only [d,Patch.TranslatedDiskLp.density,Patch.InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using
      Patch.InitialClusterEnergy.integrable_weighted_translated η c (hX s hs)
  have hBval (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : (∫x,μ s x • x)=∫a,d a • X s a :=
    integral_weighted_transport (hflow.inverse_at s hs).measurePreserving (htag s hs) (hB s hs)
  intro t htt
  have htc : t∈Icc (0:ℝ) 1 := Ioo_subset_Icc_self htt
  have hmeanI := (TaggedVelocityContinuity.pairing_toLp (hμ1 t htc)
    (memLp_top_canonicalVelocity (by linarith : 2<q) (e.vorticity_l1.memLp t htc)
      (e.vorticity_lp.memLp t htc))).1
  have hmeanEq : (∫x,μ t x • V t x)=∫a,d a • V t (X t a) :=
    integral_weighted_transport (hflow.inverse_at t htc).measurePreserving (htag t htc) hmeanI
  have hactual : (∫x,μ t x • e.velocity t x)=∫x,μ t x • V t x := by
    apply integral_congr_ae
    filter_upwards [e.canonical t htc] with x hx
    rw [hx.2]
    rfl
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s a↦d a • X s a) (F':=fun s a↦d a • V s (X s a))
    (bound:=fun a↦U*‖d a‖) (Ioo_mem_nhds htt.1 htt.2)
    (by
      filter_upwards [Icc_mem_nhds htt.1 htt.2] with s hs
      exact hdM.aestronglyMeasurable.smul (hX s hs).aestronglyMeasurable)
    (hBI t htc) (hdM.aestronglyMeasurable.smul ((hV t htc).comp (hX t htc)).aestronglyMeasurable)
    (Eventually.of_forall fun a s hs↦by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hspeed s (Ioo_subset_Icc_self hs) _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    (hdI.norm.const_mul U)
    (Eventually.of_forall fun a s hs↦(((hprops.1 0 (by norm_num) a).2.2 s (Ioo_subset_Icc_self hs)).1).const_smul (d a))
  rw [←hmeanEq,←hactual] at hdiff
  apply hdiff.2.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds htt.1 htt.2] with s hs
  exact hBval s hs

theorem continuous_rate {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (ht:Flow.ExactTransport μ μ₀ e.flow) (hμ₀:MemLp μ₀ 1 volume) :
    Continuous (fun t:Icc (0:ℝ) 1↦∫x,μ t x • e.velocity t x) := by
  have htag:=BoundedMaterialTagContinuity.strongLp_tag hq e h1 hTop ht le_rfl (by simp) hμ₀
  have hu:=UniformCanonicalTopConvergence.strong_top (by linarith : 2<q)
    e.vorticity_l1 e.vorticity_lp e.canonical
  exact TaggedVelocityContinuity.continuous_mean htag hu

end EulerLean.Euler.TaggedCentroidDynamics
