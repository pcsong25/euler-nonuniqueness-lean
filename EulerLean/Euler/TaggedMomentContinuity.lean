import EulerLean.Euler.BoundedMaterialTagContinuity
import EulerLean.Patch.TransportedDiskSupport

/-!
# Actual uniform continuity of tagged continuous and polynomial moments

Source PDF67–68, the moment step of Corollary6.6. The generic integral
lemmas first prove genuine weighted integrability from actual L1 density,
a continuous observable and an essential carrier. Integral subtraction
then has a true bound by the ACTUAL finite L1 norm of the density difference.
Compactness supplies the observable bound; it is not a final hypothesis.
All output Bochner integrals explicitly have a complete target space.

For the literal disk tags carried by actual bounded-data Euler evolutions,
initial center convergence gives a genuine common bound on all centers.
The actual inverse-composition formula and proved classical displacement
supply ONE essential closed carrier for every approximation and the limit,
before all physical times. No current carrier or moment integrability is
assumed. The derived strong tag L1 convergence then gives uniform-in-time
convergence of every actual continuous observable on that carrier, including
all real or complex polynomial moments and the centroid itself.

The tag is transported by the SAME stored RLF as its total vorticity.
No selected subsequence, current tag regularity/support, moment convergence,
centroid time derivative, velocity-mean convergence or crossing continuity
is an input. The full named finite-data Corollary6.6 remains separate.
-/

noncomputable section
namespace EulerLean.Euler.TaggedMomentContinuity
open Set Filter MeasureTheory Compactness Metric
open scoped Topology ENNReal

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integrable_weighted {f:Plane→ℝ} (hf:MemLp f 1 volume) {K:Set Plane}
    (hs:∀ᵐx∂(volume:Measure Plane),x∉K→f x=0) {φ:Plane→E} (hφ:Continuous φ)
    {B:ℝ} (hB:0≤B) (hb:∀x∈K,‖φ x‖≤B) : Integrable (fun x↦f x • φ x) volume := by
  apply ((memLp_one_iff_integrable.mp hf).norm.const_mul B).mono'
    (hf.aestronglyMeasurable.smul hφ.aestronglyMeasurable)
  filter_upwards [hs] with x hx
  change ‖f x • φ x‖ ≤ B*‖f x‖
  by_cases hin:x∈K
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hb x hin) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [hx hin,zero_smul,norm_zero]
    positivity

lemma norm_moment_sub_le [CompleteSpace E] {f g:Plane→ℝ} (hf:MemLp f 1 volume) (hg:MemLp g 1 volume) {K:Set Plane}
    (hsf:∀ᵐx∂(volume:Measure Plane),x∉K→f x=0) (hsg:∀ᵐx∂(volume:Measure Plane),x∉K→g x=0)
    {φ:Plane→E} (hφ:Continuous φ) {B:ℝ} (hB:0≤B) (hb:∀x∈K,‖φ x‖≤B) :
    ‖(∫x,f x • φ x)-(∫x,g x • φ x)‖≤B*(eLpNorm (f-g) 1 volume).toReal := by
  have hI := integrable_weighted hf hsf hφ hB hb
  have hJ := integrable_weighted hg hsg hφ hB hb
  rw [←integral_sub hI hJ]
  have hh := norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp (hf.sub hg)).norm.const_mul B)
    (f:=fun x↦f x • φ x-g x • φ x) (by
      filter_upwards [hsf,hsg] with x hfx hgx
      by_cases hx:x∈K
      · rw [←sub_smul,norm_smul]
        exact (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)
      · simp only [hfx hx,hgx hx,zero_smul,sub_self,norm_zero,Pi.sub_apply,mul_zero]
        exact le_rfl)
  rw [integral_const_mul,integral_norm_vorticity_eq_eLpNorm_one_toReal (hf.sub hg)] at hh
  exact hh

theorem uniform_moments [CompleteSpace E] {f:ℕ→ℝ→Plane→ℝ} {g:ℝ→Plane→ℝ}
    (h:UniformStrongLpConvergence f g 1 le_rfl volume) {K:Set Plane} (hK:IsCompact K)
    (hsf:∀n t,t∈Icc (0:ℝ) 1→∀ᵐx∂(volume:Measure Plane),x∉K→f n t x=0)
    (hsg:∀t,t∈Icc (0:ℝ) 1→∀ᵐx∂(volume:Measure Plane),x∉K→g t x=0)
    {φ:Plane→E} (hφ:Continuous φ) :
    (∀n t,t∈Icc (0:ℝ) 1→Integrable (fun x↦f n t x • φ x) volume) ∧
    (∀t,t∈Icc (0:ℝ) 1→Integrable (fun x↦g t x • φ x) volume) ∧
    TendstoUniformlyOn (fun n t↦∫x,f n t x • φ x) (fun t↦∫x,g t x • φ x)
      atTop (Icc (0:ℝ) 1) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  have hc (x:Plane) (hx:x∈K) : ‖φ x‖≤C := (hB x hx).trans (le_max_left _ _)
  refine ⟨fun n t ht↦integrable_weighted ((h.sequence_path n).memLp t ht) (hsf n t ht) hφ hC hc,
    fun t ht↦integrable_weighted (h.limit_path.memLp t ht) (hsg t ht) hφ hC hc,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h.uniform (ε/(C+1)) (by positivity)] with n hn
  intro t ht
  have hsmall := hn t ht
  rw [←MemLp.toLp_sub,Lp.norm_toLp] at hsmall
  have hb := norm_moment_sub_le ((h.sequence_path n).memLp t ht) (h.limit_path.memLp t ht)
    (hsf n t ht) (hsg t ht) hφ hC hc
  rw [dist_eq_norm,norm_sub_rev]
  have hh := mul_le_mul_of_nonneg_left hsmall.le hC
  have hd : C*(ε/(C+1))<ε := by
    have heq : (C+1)*(ε/(C+1))=ε := mul_div_cancel₀ ε (by positivity)
    nlinarith [div_pos hε (show 0<C+1 by positivity)]
  exact hb.trans_lt (hh.trans_lt hd)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma disk_tag_carrier {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {L:ℝ} (hL:(eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ ⊤ volume).toReal≤L)
    {μ:ℝ→Plane→ℝ} {η:ℝ} {c:Plane} {B:ℝ} (hc:‖c‖≤B)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) e.flow) :
    ∀t∈Icc (0:ℝ) 1,∀ᵐx∂(volume:Measure Plane),
      x∉closedBall (0:Plane) (B+η+(2*Real.pi+1)*L)→μ t x=0 := by
  intro t htt
  filter_upwards [BoundedMaterialTagContinuity.representation hq e h1 hTop ht t htt] with x hx
  intro hout
  rw [hx]
  apply Patch.DiskDensity.density_of_notMem
  intro hin
  let y := CanonicalRegularFlow.inverse e.vorticity t x
  have hnear : ‖y-c‖<η := by simpa only [mem_ball,dist_zero_right,sub_eq_add_neg] using hin
  have hmove : ‖x-y‖≤(2*Real.pi+1)*L := by
    rw [norm_sub_rev]
    exact BoundedMaterialTagContinuity.inverse_displacement hq e h1 hTop hL t htt x
  have htri : ‖x‖≤‖x-y‖+‖y-c‖+‖c‖ := by
    calc
      _ ≤ ‖x-c‖+‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (x-c) c
      _ ≤ _ := add_le_add (by simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-c)) le_rfl
  have ho : B+η+(2*Real.pi+1)*L<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hout
  linarith

theorem actual_disk_moments [CompleteSpace E] {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn:ℕ→Plane} {c:Plane} (hc:Tendsto cn atTop (𝓝 c)) {η:ℝ} (hη:0<η)
    {μn:ℕ→ℝ→Plane→ℝ} {μ:ℝ→Plane→ℝ}
    (htn:∀n,Flow.ExactTransport (μn n) (Patch.TranslatedDiskLp.density η (cn n)) (e n).flow)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) target.flow)
    {φ:Plane→E} (hφ:Continuous φ) :
    (∀n t,t∈Icc (0:ℝ) 1→Integrable (fun x↦μn n t x • φ x) volume) ∧
    (∀t,t∈Icc (0:ℝ) 1→Integrable (fun x↦μ t x • φ x) volume) ∧
    TendstoUniformlyOn (fun n t↦∫x,μn n t x • φ x) (fun t↦∫x,μ t x • φ x)
      atTop (Icc (0:ℝ) 1) := by
  obtain ⟨B₀,hB₀⟩ := (isBounded_range_of_tendsto cn hc).exists_norm_le
  let B := max B₀ ‖c‖
  let K := max L ((eLpNorm ν 1 volume).toReal+(eLpNorm ν ⊤ volume).toReal)
  have hsN (n:ℕ) := disk_tag_carrier (L:=K) (B:=B) hq (e n) (hInit1.sequence_memLp n) (hTop n)
    ((hL n).trans (le_max_left _ _)) ((hB₀ (cn n) (mem_range_self n)).trans (le_max_left _ _)) (htn n)
  have hs := disk_tag_carrier (L:=K) (B:=B) hq target hInit1.limit_memLp hνTop
    (show (eLpNorm ν 1 volume).toReal+(eLpNorm ν ⊤ volume).toReal≤K from le_max_right _ _)
    (show ‖c‖≤B from le_max_right _ _) ht
  have htag := (BoundedMaterialTagContinuity.actual_disk_tags hq e hTop hsupport hM hL target hνTop hcν
    hInit1 hInitq hc hη htn ht).1
  exact uniform_moments htag (isCompact_closedBall (0:Plane) (B+η+(2*Real.pi+1)*K)) hsN hs hφ

end EulerLean.Euler.TaggedMomentContinuity
