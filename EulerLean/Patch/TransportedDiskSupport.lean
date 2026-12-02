import EulerLean.Euler.BoundedDiskFlowImages
import EulerLean.Patch.TranslatedDiskLp
import EulerLean.Patch.SourceEssentialSupport

/-!
# Genuine tagged disk supports and their Hausdorff convergence

Source PDF67–68, the tagged-support step of Corollary6.6. The actual
normalized translated open disk has density measure equal to its positive
constant times Lebesgue measure restricted to that disk. Primary measure
support and positivity of Lebesgue measure on open sets prove that its
GENUINE essential support is exactly the closed disk, including its boundary.
No pointwise representative support is substituted for measure support.

For ANY actual bounded-data Euler evolution and material tag transported
by its SAME stored RLF, the proved common-conull flow identification
transfers exact transport to the continuous canonical map. The audited
measure-preserving transport theorem then gives EVERY-time equality of
the current tag's essential support with the actual closed-disk image.
The current tag's measurability and positivity are derived there from
true inverse MP and exact transport; no current tag regularity is assumed.

The final result combines that exact identification with the DERIVED
uniform map/image convergence: genuine tagged essential supports converge
in Hausdorff distance uniformly in physical time as their initial disk
centers converge. Initial L1/Lq convergence and common finite L1/Lq/top
bounds concern the actual total data. The tag itself is the literal
positive unit disk transported by the same flow, regardless of the signed
strength assigned to it in the total vorticity. No tagged norm convergence,
centroid/moment derivative, section crossing or full named6.6 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.TransportedDiskSupport
open Set Filter MeasureTheory Metric Euler HighMomentInterpolation SourceEssentialSupport
open scoped Topology ENNReal

lemma support_smul {μ : Measure Plane} {a : ℝ≥0∞} (ha : a≠0) :
    (a • μ).support=μ.support :=
  Subset.antisymm Measure.smul_absolutelyContinuous.support_mono
    (Measure.absolutelyContinuous_smul ha).support_mono

lemma support_restrict_ball (c:Plane) {r:ℝ} (hr:0<r) :
    ((volume:Measure Plane).restrict (ball c r)).support=closedBall c r := by
  apply Subset.antisymm
  · intro x hx
    have hh := Measure.support_restrict_subset (μ:=(volume:Measure Plane)) hx
    rw [closure_ball c hr.ne'] at hh
    exact hh.1
  · rw [←closure_ball c hr.ne']
    apply closure_minimal ?_ Measure.isClosed_support
    have hh := Measure.interior_inter_support (μ:=(volume:Measure Plane)) (s:=ball c r)
    simpa only [isOpen_ball.interior_eq,Measure.support_eq_univ,inter_univ] using hh

lemma densityMeasure_disk (η:ℝ) (c:Plane) :
    densityMeasure (TranslatedDiskLp.density η c)=
      ENNReal.ofReal ((Real.pi*η^2)⁻¹) • (volume:Measure Plane).restrict (ball c η) := by
  have he : (fun x↦ENNReal.ofReal (TranslatedDiskLp.density η c x))=
      (ball c η).indicator (fun _↦ENNReal.ofReal ((Real.pi*η^2)⁻¹)) := by
    funext x
    have hxiff : x+ -c∈ball (0:Plane) η ↔ x∈ball c η := by
      simp only [mem_ball,dist_eq_norm,sub_eq_add_neg,neg_zero,add_zero]
    by_cases hx:x∈ball c η
    · simp only [TranslatedDiskLp.density,DiskDensity.density_of_mem (hxiff.mpr hx),indicator_of_mem hx]
    · simp only [TranslatedDiskLp.density,DiskDensity.density_of_notMem (not_iff_not.mpr hxiff |>.mpr hx),
        ENNReal.ofReal_zero,indicator_of_notMem hx]
  rw [densityMeasure,he,withDensity_indicator measurableSet_ball,withDensity_const]

lemma essentialSupport_disk {η:ℝ} (hη:0<η) (c:Plane) :
    essentialSupport (TranslatedDiskLp.density η c)=closedBall c η := by
  rw [essentialSupport,densityMeasure_disk,support_smul, support_restrict_ball c hη]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem canonical_tag_support {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {η:ℝ} (hη:0<η) (c:Plane)
    (ht:Flow.ExactTransport μ (TranslatedDiskLp.density η c) e.flow) :
    ∀t∈Icc (0:ℝ) 1,essentialSupport (μ t)=
      CanonicalRegularFlow.forward e.vorticity t '' closedBall c η := by
  have h3 : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq e.vorticity_lp
  have hf := EvolutionCanonicalFlow.regularLagrangianFlow e h1 hTop h3
  have he := EvolutionCanonicalFlow.flow_eq_canonical_forward e h1 hTop h3
  have hn := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hj := (continuous_canonical_forward_inverse e.vorticity_l1 h3
    (fun t htt↦(hn t htt).1) (fun t htt↦(hn t htt).2.le)).1
  have htag : Flow.ExactTransport μ (TranslatedDiskLp.density η c)
      (CanonicalRegularFlow.forward e.vorticity) := by
    intro t htt
    filter_upwards [ht t htt,he] with a hta hea
    rw [←hea t htt]
    exact hta
  intro t htt
  have hc : IsCompact (essentialSupport (TranslatedDiskLp.density η c)) := by
    rw [essentialSupport_disk hη c]
    exact isCompact_closedBall _ _
  have hp : ∀ᵐx∂(volume:Measure Plane),0≤TranslatedDiskLp.density η c x :=
    Eventually.of_forall (fun x↦DiskDensity.density_nonneg η (x+ -c))
  have hh := essentialSupport_eq_image (hf.inverse_at t htt) (htag t htt)
    (TranslatedDiskLp.memLp η c 1) hp hc
    (hj.comp (show Continuous (fun x:Plane↦((⟨t,htt⟩:Icc (0:ℝ) 1),x)) by fun_prop))
  rwa [essentialSupport_disk hη c] at hh

theorem actual_supports {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:Compactness.InitialLpConvergence data ν 1 le_rfl)
    (hInitq:Compactness.InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn:ℕ→Plane} {c:Plane} (hc:Tendsto cn atTop (𝓝 c)) {η:ℝ} (hη:0<η)
    {μn:ℕ→ℝ→Plane→ℝ} {μ:ℝ→Plane→ℝ}
    (htn:∀n,Flow.ExactTransport (μn n) (TranslatedDiskLp.density η (cn n)) (e n).flow)
    (ht:Flow.ExactTransport μ (TranslatedDiskLp.density η c) target.flow) :
    TendstoUniformlyOn (fun n t↦hausdorffDist (essentialSupport (μn n t)) (essentialSupport (μ t)))
      (fun _↦0) atTop (Icc (0:ℝ) 1) := by
  have hh := BoundedDiskFlowImages.actual_images hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq hc η
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hh) ε hε] with n hn
  intro t htt
  rw [canonical_tag_support hq (e n) (hInit1.sequence_memLp n) (hTop n) hη (cn n) (htn n) t htt,
    canonical_tag_support hq target hInit1.limit_memLp hνTop hη c ht t htt]
  exact hn t htt

end EulerLean.Patch.TransportedDiskSupport
