import EulerLean.Euler.TaggedCentroidDynamics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual closed-time C1 centroid curves and their true FTC

Source PDF67–68, the centroid regularity step of Corollary6.6. A genuine
strong L1 tag path and its DERIVED common carrier make every continuous
weighted moment continuous. For the actual disk tag, these hypotheses
are derived from the same bounded-data Euler RLF and exact transport.
No original joint tag measurability or centroid regularity is assumed.

The already proved actual interior centroid derivative and continuous
literal velocity average give the PRIMARY interval FTC. The genuine
clamped-rate Bochner primitive is a global C1 extension agreeing with the
ORIGINAL centroid at EVERY closed physical time. Its actual derivative
there is the original tagged velocity average, including the endpoints.
The original raw centroid itself is asserted C1 ON the closed interval;
arbitrary values of its representative outside the slab acquire no
unsupported two-sided endpoint derivative.

Actual initial RLF identity and exact transport give the literal disk
center at zero. The last theorem states the true every-time FTC from that
center, with rate integrability established beforehand. No initial moment,
FTC, centroid jet, current carrier or C1 extension is a final input.
Transverse crossing continuity and the full named Corollary6.6 remain
separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.TaggedCentroidC1
open Set Filter MeasureTheory Compactness Metric
open scoped Topology ENNReal

lemma continuous_moment {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ:ℝ→Plane→ℝ} (hμ:StrongLpPath μ 1 le_rfl volume) {K:Set Plane} (hK:IsCompact K)
    (hs:∀t,t∈Icc (0:ℝ) 1→∀ᵐx∂(volume:Measure Plane),x∉K→μ t x=0)
    {φ:Plane→E} (hφ:Continuous φ) : Continuous (fun t:Icc (0:ℝ) 1↦∫x,μ t x • φ x) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  have hbound (x:Plane) (hx:x∈K) : ‖φ x‖≤C := (hB x hx).trans (le_max_left _ _)
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hμ.tendsto_eLpNorm_sub_toReal t).const_mul C
  simp only [mul_zero] at ht
  exact squeeze_zero (fun _↦norm_nonneg _) (fun s↦TaggedMomentContinuity.norm_moment_sub_le
    (hμ.memLp s s.2) (hμ.memLp t t.2) (hs s s.2) (hs t t.2) hφ hC hbound) ht

theorem exists_centroid_extension {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {η:ℝ} (hη:0<η) (c:Plane)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow) :
    ∃B:ℝ→Plane,ContDiff ℝ 1 B ∧
      (∀t∈Icc (0:ℝ) 1,B t=∫x,μ t x • x) ∧
      (∀t∈Icc (0:ℝ) 1,HasDerivAt B (∫x,μ t x • e.velocity t x) t) ∧
      ContDiffOn ℝ 1 (fun t↦∫x,μ t x • x) (Icc (0:ℝ) 1) := by
  let b (t:ℝ) := ∫x,μ t x • x
  let g (t:ℝ) := ∫x,μ t x • e.velocity t x
  have hpath:=BoundedMaterialTagContinuity.strongLp_tag hq e h1 hTop ht le_rfl (by simp)
    (Patch.TranslatedDiskLp.memLp η c 1)
  let K := (eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ ⊤ volume).toReal
  have hs:=TaggedMomentContinuity.disk_tag_carrier hq e h1 hTop (le_refl K) (le_refl ‖c‖) ht
  have hb : Continuous (fun t:Icc (0:ℝ) 1↦b t) :=
    continuous_moment hpath (isCompact_closedBall (0:Plane) (‖c‖+η+(2*Real.pi+1)*K)) hs continuous_id
  have hg : Continuous (fun t:Icc (0:ℝ) 1↦g t) :=
    TaggedCentroidDynamics.continuous_rate hq e h1 hTop ht (Patch.TranslatedDiskLp.memLp η c 1)
  let G (s:ℝ) := g (projIcc 0 1 zero_le_one s)
  have hG : Continuous G := hg.comp (continuous_projIcc (h:=zero_le_one))
  have hGval (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : G s=g s := by simp only [G,projIcc_of_mem zero_le_one hs]
  have hBcont : ContinuousOn b (Icc (0:ℝ) 1) := continuousOn_iff_continuous_domRestrict.mpr hb
  have hFTC (t:ℝ) (htt:t∈Icc (0:ℝ) 1) : b t=b 0+∫s in 0..t,G s := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt.1
      (hBcont.mono (Icc_subset_Icc le_rfl htt.2))
      (fun s hs↦by
        rw [hGval s ⟨hs.1.le,hs.2.le.trans htt.2⟩]
        exact TaggedCentroidDynamics.centroid_hasDerivAt hq e h1 hTop hη c ht s
          ⟨hs.1,hs.2.trans_le htt.2⟩)
      (hG.intervalIntegrable 0 t)
    exact (sub_eq_iff_eq_add.mp hi.symm).trans (add_comm _ _)
  let B (t:ℝ) := b 0+∫s in 0..t,G s
  have hD (t:ℝ) : HasDerivAt B (G t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add (b 0)
  have hC : ContDiff ℝ 1 B := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t↦(hD t).differentiableAt,?_⟩
    have he : deriv B=G := funext (fun t↦(hD t).deriv)
    rw [he]
    exact hG
  refine ⟨B,hC,fun t htt↦(hFTC t htt).symm,?_,?_⟩
  · intro t htt
    change HasDerivAt B (g t) t
    rw [←hGval t htt]
    exact hD t
  · exact hC.contDiffOn.congr (fun t htt↦hFTC t htt)

theorem centroid_initial {q:ℝ} {hq₁:1<q} {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) {μ:ℝ→Plane→ℝ} {η:ℝ} (hη:0<η) (c:Plane)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow) :
    (∫x,μ 0 x • x)=c := by
  have he : μ 0=ᵐ[volume] Patch.TranslatedDiskLp.density η c := by
    filter_upwards [e.regularLagrangianFlow.trajectories,ht 0 (by norm_num)] with x hx hh
    rwa [hx.2.1] at hh
  have hI : (∫x,μ 0 x • x)=∫x,Patch.TranslatedDiskLp.density η c x • x :=
    integral_congr_ae (he.mono fun x hx↦by change μ 0 x • x=_; rw [hx])
  rw [hI]
  have hh := Patch.InitialClusterEnergy.center_translatedDensity hη c
  change (∫x,Patch.InitialClusterEnergy.translatedDensity η c x • x)=c at hh
  simpa only [Patch.TranslatedDiskLp.density,Patch.InitialClusterEnergy.translatedDensity,sub_eq_add_neg] using hh

theorem centroid_integral_equation {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {η:ℝ} (hη:0<η) (c:Plane)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow) :
    ∀t∈Icc (0:ℝ) 1,
      IntervalIntegrable (fun s↦∫x,μ s x • e.velocity s x) volume 0 t ∧
      (∫x,μ t x • x)=c+∫s in 0..t,∫x,μ s x • e.velocity s x := by
  obtain ⟨B,hC,hB,hD,_⟩ := exists_centroid_extension hq e h1 hTop hη c ht
  have hg : ContinuousOn (fun s↦∫x,μ s x • e.velocity s x) (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (TaggedCentroidDynamics.continuous_rate hq e h1 hTop ht (Patch.TranslatedDiskLp.memLp η c 1))
  intro t htt
  have hI : IntervalIntegrable (fun s↦∫x,μ s x • e.velocity s x) volume 0 t :=
    (hg.mono (Icc_subset_Icc le_rfl htt.2)).intervalIntegrable_of_Icc htt.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt.1 hC.continuous.continuousOn
    (fun s hs↦hD s ⟨hs.1.le,hs.2.le.trans htt.2⟩) hI
  rw [hB t htt,hB 0 (by norm_num),centroid_initial e hη c ht] at he
  exact ⟨hI,(sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)⟩

end EulerLean.Euler.TaggedCentroidC1
