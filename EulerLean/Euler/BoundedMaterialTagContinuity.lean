import EulerLean.Euler.BoundedDataFlowContinuity
import EulerLean.Euler.ContinuousTransport
import EulerLean.Euler.UniformInverseTransport
import EulerLean.Patch.TranslatedDiskLp

/-!
# Whole-sequence strong continuity of actual material tags

Source PDF67–68, the composition step for the tagged components in
Corollary6.6. Actual total bounded-data evolutions converge from genuine
initial L1/Lq convergence, q>=3, with common finite L1/Lq and L1/top bounds.
The actual continuous canonical inverse maps therefore converge uniformly.
A material tag is transported by the SAME stored RLF as its total vorticity.
No current tag path, tag convergence or inverse convergence is assumed.

True MP and the actual inverse identification derive the tag's canonical
inverse-composition representative. Genuine continuous MP composition
constructs EVERY finite-Lp tag path from its actual initial Lp datum.
The actual classical trajectory displacement derives ONE common inverse
displacement bound from the conserved total norms. The audited density/
composition theorem then yields strong C_tL1 and C_tLq convergence for
the SAME original tags, retaining per-time spatial exceptional sets.

The general tag theorem has genuine initial tag L1/Lq convergence and an
actual compact essential support for its limiting tag datum as inputs.
The disk corollary DISCHARGES these from translation continuity and the
literal normalized translated disk. It assumes only exact SAME-flow tag
transport in addition to the actual total-data inputs and center convergence.
No current tag measurability, finite norm, strong path, support, assigned
centroid derivative or crossing continuity is an extra hypothesis. The
full finite-data Corollary6.6 still needs tagged moments and crossing steps.
-/

noncomputable section
namespace EulerLean.Euler.BoundedMaterialTagContinuity
open Set Filter MeasureTheory Compactness
open scoped Topology ENNReal

theorem representation {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (ht:Flow.ExactTransport μ μ₀ e.flow) :
    ∀t∈Icc (0:ℝ) 1,μ t=ᵐ[volume] (fun x↦μ₀ (CanonicalRegularFlow.inverse e.vorticity t x)) := by
  have h3 : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq e.vorticity_lp
  intro t htt
  have he := EvolutionCanonicalFlow.inverse_eq_canonical_inverse e h1 hTop h3 t htt
  have hb := ((e.regularLagrangianFlow.inverse_at t htt).transport_iff (μ t) μ₀).mp (ht t htt)
  filter_upwards [he,hb] with x hex hbx
  rw [hbx,hex]

theorem strongLp_tag {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (ht:Flow.ExactTransport μ μ₀ e.flow)
    {p:ℝ≥0∞} (hp:1≤p) (hpf:p≠⊤) (hμ₀:MemLp μ₀ p volume) : StrongLpPath μ p hp volume := by
  have h3 : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq e.vorticity_lp
  have hn := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hj := (continuous_canonical_forward_inverse e.vorticity_l1 h3
    (fun t htt↦(hn t htt).1) (fun t htt↦(hn t htt).2.le)).2
  have hpath := strongLpPath_inverse_transport (EvolutionCanonicalFlow.regularLagrangianFlow e h1 hTop h3)
    hj hp hpf hμ₀
  exact hpath.congr_ae (fun t htt↦(representation hq e h1 hTop ht t htt).symm)

theorem inverse_displacement {q:ℝ} {hq₁:1<q} (hq:3≤q) {w₀:Plane→ℝ}
    (e:LagrangianEulerEvolution q hq₁ w₀) (h1:MemLp w₀ 1 volume) (hTop:MemLp w₀ ⊤ volume)
    {L:ℝ} (hL:(eLpNorm w₀ 1 volume).toReal+(eLpNorm w₀ ⊤ volume).toReal≤L) :
    ∀t∈Icc (0:ℝ) 1,∀x,‖CanonicalRegularFlow.inverse e.vorticity t x-x‖≤(2*Real.pi+1)*L := by
  have h3 : StrongLpPath e.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq e.vorticity_lp
  have hn := EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hp := canonicalTwoTimeFlow_properties e.vorticity_l1 h3
    (fun t htt↦(hn t htt).1) (fun t htt↦(hn t htt).2.le.trans hL)
  have hL0 : 0≤L := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hL
  have hU : 0≤(2*Real.pi+1)*L := by positivity
  intro t htt x
  have hh := ((hp.1 t htt x).2.2 0 (by norm_num)).2.1
  change ‖CanonicalRegularFlow.inverse e.vorticity t x-x‖≤_ at hh
  simpa only [zero_sub,abs_neg,abs_of_nonneg htt.1] using
    hh.trans (mul_le_of_le_one_right hU (by simpa only [zero_sub,abs_neg,abs_of_nonneg htt.1] using htt.2))

theorem actual_tags {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {a₀:ℕ→Plane→ℝ} {b₀:Plane→ℝ}
    (hTag1:InitialLpConvergence a₀ b₀ 1 le_rfl)
    (hTagq:InitialLpConvergence a₀ b₀ (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {S:ℝ} (hS:0<S) (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.ball 0 S→b₀ x=0)
    {μn:ℕ→ℝ→Plane→ℝ} {μ:ℝ→Plane→ℝ}
    (htn:∀n,Flow.ExactTransport (μn n) (a₀ n) (e n).flow)
    (ht:Flow.ExactTransport μ b₀ target.flow) :
    UniformStrongLpConvergence μn μ 1 le_rfl volume ∧
      UniformStrongLpConvergence μn μ (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume := by
  have hInv := (BoundedDataFlowContinuity.forward_inverse_of_twoTime
    (BoundedDataFlowContinuity.twoTime hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq)).2
  have hConv := UniformInverseTransport.uniformLocalInverseConvergence_of_tendstoUniformlyOn hInv
  have h3n (n:ℕ) : StrongLpPath (e n).vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using (e n).vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq (e n).vorticity_lp
  have h3 : StrongLpPath target.vorticity 3 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using target.vorticity_l1.interpolate_one
      (by norm_num : (1:ℝ)<3) hq target.vorticity_lp
  have hflowN (n:ℕ) := EvolutionCanonicalFlow.regularLagrangianFlow
    (e n) (hInit1.sequence_memLp n) (hTop n) (h3n n)
  have hflow := EvolutionCanonicalFlow.regularLagrangianFlow target hInit1.limit_memLp hνTop h3
  let K := max L ((eLpNorm ν 1 volume).toReal+(eLpNorm ν ⊤ volume).toReal)
  have hK : 0≤K := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (le_max_right _ _)
  have hU : 0≤(2*Real.pi+1)*K := by positivity
  have hDn (n:ℕ) (t:ℝ) (htt:t∈Icc (0:ℝ) 1) :
      ∀ᵐx∂(volume:Measure Plane),‖CanonicalRegularFlow.inverse (e n).vorticity t x-x‖≤(2*Real.pi+1)*K :=
    Eventually.of_forall (inverse_displacement hq (e n) (hInit1.sequence_memLp n) (hTop n)
      ((hL n).trans (le_max_left _ _)) t htt)
  have hD (t:ℝ) (htt:t∈Icc (0:ℝ) 1) :
      ∀ᵐx∂(volume:Measure Plane),‖CanonicalRegularFlow.inverse target.vorticity t x-x‖≤(2*Real.pi+1)*K :=
    Eventually.of_forall (inverse_displacement hq target hInit1.limit_memLp hνTop (le_max_right _ _) t htt)
  have hh := uniformStrongLp_one_and_q_of_inverse_compositions hq₁ hTag1 hTagq hConv
    (fun n t htt↦((hflowN n).inverse_at t htt).inverse_measurePreserving)
    (fun t htt↦(hflow.inverse_at t htt).inverse_measurePreserving) hU hS hDn hD hs
    (fun n↦representation hq (e n) (hInit1.sequence_memLp n) (hTop n) (htn n))
    (fun n↦strongLp_tag hq (e n) (hInit1.sequence_memLp n) (hTop n) (htn n)
      le_rfl (by simp) (hTag1.sequence_memLp n))
    (fun n↦strongLp_tag hq (e n) (hInit1.sequence_memLp n) (hTop n) (htn n)
      (one_le_ofReal_of_one_lt hq₁) ENNReal.ofReal_ne_top (hTagq.sequence_memLp n))
  exact ⟨BoundedDataContinuity.congr_limit hh.1 (fun t htt↦(representation hq target hInit1.limit_memLp hνTop ht t htt).symm),
    BoundedDataContinuity.congr_limit hh.2 (fun t htt↦(representation hq target hInit1.limit_memLp hνTop ht t htt).symm)⟩

theorem actual_disk_tags {q:ℝ} {hq₁:1<q} (hq:3≤q) {data:ℕ→Plane→ℝ}
    (e:∀n,LagrangianEulerEvolution q hq₁ (data n))
    (hTop:∀n,MemLp (data n) ⊤ volume) {R M L:ℝ}
    (hsupport:∀n,tsupport (data n)⊆Metric.closedBall (0:Plane) R)
    (hM:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) (ENNReal.ofReal q) volume).toReal≤M)
    (hL:∀n,(eLpNorm (data n) 1 volume).toReal+(eLpNorm (data n) ⊤ volume).toReal≤L)
    {ν:Plane→ℝ} (target:LagrangianEulerEvolution q hq₁ ν)
    (hνTop:MemLp ν ⊤ volume) (hcν:HasCompactSupport ν)
    (hInit1:InitialLpConvergence data ν 1 le_rfl)
    (hInitq:InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn:ℕ→Plane} {c:Plane} (hc:Tendsto cn atTop (𝓝 c)) {η:ℝ} (hη:0<η)
    {μn:ℕ→ℝ→Plane→ℝ} {μ:ℝ→Plane→ℝ}
    (htn:∀n,Flow.ExactTransport (μn n) (Patch.TranslatedDiskLp.density η (cn n)) (e n).flow)
    (ht:Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) target.flow) :
    UniformStrongLpConvergence μn μ 1 le_rfl volume ∧
      UniformStrongLpConvergence μn μ (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) volume := by
  have hD (p:ℝ≥0∞) (hp:1≤p) (hpf:p≠⊤) : InitialLpConvergence
      (fun n↦Patch.TranslatedDiskLp.density η (cn n)) (Patch.TranslatedDiskLp.density η c) p hp := by
    have : Fact (1≤p) := ⟨hp⟩
    exact ⟨fun n↦Patch.TranslatedDiskLp.memLp η (cn n) p,Patch.TranslatedDiskLp.memLp η c p,
      ((Patch.TranslatedDiskLp.continuous_class η hp hpf).tendsto c).comp hc⟩
  let S := ‖c‖+η+1
  have hS : 0<S := by dsimp only [S]; positivity
  have hs : ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball 0 S→Patch.TranslatedDiskLp.density η c x=0 := by
    filter_upwards [] with x
    intro hx
    apply Patch.DiskDensity.density_of_notMem
    intro hin
    have hn : ‖x-c‖<η := by
      simpa only [Metric.mem_ball,dist_zero_right,sub_eq_add_neg] using hin
    have hout : S≤‖x‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx
    have hh : ‖x‖≤‖x-c‖+‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (x-c) c
    dsimp only [S] at hout
    linarith
  exact actual_tags hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq
    (hD 1 le_rfl (by simp)) (hD (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁) ENNReal.ofReal_ne_top)
    hS hs htn ht

end EulerLean.Euler.BoundedMaterialTagContinuity
