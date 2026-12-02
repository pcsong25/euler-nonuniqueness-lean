import EulerLean.Euler.TaggedCentroidC1
import EulerLean.Foundation.TransverseCrossing

/-!
# Genuine transverse crossings of actual transported disk centroids

Source PDF67–68, Corollary6.6. Primary compact-time continuous
postcomposition and a genuine bilinear evaluation CLM transfer uniform
curve and derivative convergence to a FIXED actual C1 section. The actual
chain rule identifies its derivative, without assigning a section jet.

For actual bounded-data Euler evolutions carrying the SAME literal disk
labels, the previously proved moment and velocity-mean convergence derive
closed-time C1 centroid extensions with BOTH uniform convergences. The
extensions agree with the ORIGINAL centroid at EVERY physical time; their
actual closed-time derivatives are the original weighted velocities.
Neither a centroid derivative nor a current support or convergence oracle
is an input.

At an actual interior transverse zero of the limiting section, the proved
scalar MVT/IVT theorem DERIVES a small common interval, eventual unique
crossings for the original transported centroids, and convergence of ANY
eventual crossing selection there. There is no supplied crossing, time
retuning, sign interval, or crossing-continuity certificate. Endpoint
persistence and the complete literal finite-data packaging remain outside
this component; the physical interval is [0,1].
-/

noncomputable section
namespace EulerLean.Euler.TaggedTransverseCrossing
open Set Filter MeasureTheory Compactness
open scoped Topology ENNReal

lemma uniform_postcomp {Time E F : Type*} [TopologicalSpace Time] [CompactSpace Time]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {fn : ℕ → Time → E} {f : Time → E} (hfn : ∀ n, Continuous (fn n))
    (hf : Continuous f) (hF : TendstoUniformly fn f atTop) {H : E → F} (hH : Continuous H) :
    TendstoUniformly (fun n t ↦ H (fn n t)) (fun t ↦ H (f t)) atTop := by
  let Fn (n : ℕ) : C(Time,E) := ⟨fn n,hfn n⟩
  let G : C(Time,E) := ⟨f,hf⟩
  let P : C(E,F) := ⟨H,hH⟩
  have hh : Tendsto Fn atTop (𝓝 G) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hF
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (P.continuous_postcomp.tendsto G |>.comp hh)

lemma deriv_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E} (hB : ContDiff ℝ 1 B) {H : E → ℝ} (hH : ContDiff ℝ 1 H) (t : ℝ) :
    deriv (H ∘ B) t = fderiv ℝ H (B t) (deriv B t) :=
  ((hH.differentiable (by norm_num) (B t)).hasFDerivAt.comp_hasDerivAt t
    (hB.differentiable (by norm_num) t).hasDerivAt).deriv

lemma uniform_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Bn : ℕ → ℝ → E} {B : ℝ → E} (hBn : ∀ n, ContDiff ℝ 1 (Bn n))
    (hB : ContDiff ℝ 1 B) {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    (hF : TendstoUniformlyOn Bn B atTop (Icc (0 : ℝ) 1))
    (hD : TendstoUniformlyOn (fun n ↦ deriv (Bn n)) (deriv B) atTop (Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n ↦ H ∘ Bn n) (H ∘ B) atTop (Icc (0 : ℝ) 1) ∧
    TendstoUniformlyOn (fun n ↦ deriv (H ∘ Bn n)) (deriv (H ∘ B)) atTop (Icc (0 : ℝ) 1) := by
  let Time := Icc (0 : ℝ) 1
  have hv : TendstoUniformly (fun n (t : Time) ↦ Bn n t) (fun t ↦ B t) atTop :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hF
  have hd : TendstoUniformly (fun n (t : Time) ↦ deriv (Bn n) t) (fun t ↦ deriv B t) atTop :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hD
  have hc : ∀ n, Continuous (fun t : Time ↦ Bn n t) := fun n ↦ (hBn n).continuous.comp continuous_subtype_val
  have hcc : Continuous (fun t : Time ↦ B t) := hB.continuous.comp continuous_subtype_val
  have hdf := uniform_postcomp hc hcc hv (hH.continuous_fderiv one_ne_zero)
  have hj := TaggedVelocityContinuity.uniform_bilinear
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
    (fun n ↦ (hH.continuous_fderiv one_ne_zero).comp (hc n))
    ((hH.continuous_fderiv one_ne_zero).comp hcc)
    (fun n ↦ (hBn n).continuous_deriv_one.comp continuous_subtype_val)
    (hB.continuous_deriv_one.comp continuous_subtype_val) hdf hd
  constructor
  · exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (uniform_postcomp hc hcc hv hH.continuous)
  · have heq : (fun n ↦ deriv (H ∘ Bn n)) =
        fun n t ↦ fderiv ℝ H (Bn n t) (deriv (Bn n) t) :=
      funext (fun n ↦ funext (deriv_section (hBn n) hH))
    have he : deriv (H ∘ B) = fun t ↦ fderiv ℝ H (B t) (deriv B t) :=
      funext (deriv_section hB hH)
    rw [heq,he,tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    simpa only [Function.comp_def,ContinuousLinearMap.id_apply] using hj

section Actual
variable {q : ℝ} {hq₁ : 1 < q} (hq : 3 ≤ q) {data : ℕ → Plane → ℝ}
    (e : ∀ n, LagrangianEulerEvolution q hq₁ (data n))
    (hTop : ∀ n, MemLp (data n) ⊤ volume) {R M L : ℝ}
    (hsupport : ∀ n, tsupport (data n) ⊆ Metric.closedBall (0 : Plane) R)
    (hM : ∀ n, (eLpNorm (data n) 1 volume).toReal +
      (eLpNorm (data n) (ENNReal.ofReal q) volume).toReal ≤ M)
    (hL : ∀ n, (eLpNorm (data n) 1 volume).toReal + (eLpNorm (data n) ⊤ volume).toReal ≤ L)
    {ν : Plane → ℝ} (target : LagrangianEulerEvolution q hq₁ ν)
    (hνTop : MemLp ν ⊤ volume) (hcν : HasCompactSupport ν)
    (hInit1 : InitialLpConvergence data ν 1 le_rfl)
    (hInitq : InitialLpConvergence data ν (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq₁))
    {cn : ℕ → Plane} {c : Plane} (hc : Tendsto cn atTop (𝓝 c)) {η : ℝ} (hη : 0 < η)
    {μn : ℕ → ℝ → Plane → ℝ} {μ : ℝ → Plane → ℝ}
    (htn : ∀ n, Flow.ExactTransport (μn n) (Patch.TranslatedDiskLp.density η (cn n)) (e n).flow)
    (ht : Flow.ExactTransport μ (Patch.TranslatedDiskLp.density η c) target.flow)

include hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq hc hη htn ht

theorem actual_centroid_extensions :
    ∃ Bn : ℕ → ℝ → Plane, ∃ B : ℝ → Plane,
      (∀ n, ContDiff ℝ 1 (Bn n)) ∧ ContDiff ℝ 1 B ∧
      (∀ n t, t ∈ Icc (0 : ℝ) 1 → Bn n t = ∫ x, μn n t x • x) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 → B t = ∫ x, μ t x • x) ∧
      (∀ n t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (Bn n) (∫ x, μn n t x • (e n).velocity t x) t) ∧
      (∀ t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt B (∫ x, μ t x • target.velocity t x) t) ∧
      TendstoUniformlyOn Bn B atTop (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n ↦ deriv (Bn n)) (deriv B) atTop (Icc (0 : ℝ) 1) := by
  have hn := fun n ↦ TaggedCentroidC1.exists_centroid_extension hq (e n)
    (hInit1.sequence_memLp n) (hTop n) hη (cn n) (htn n)
  choose Bn hBn hBne hBnd hBnOn using hn
  obtain ⟨B,hB,hBe,hBd,_⟩ := TaggedCentroidC1.exists_centroid_extension hq target
    hInit1.limit_memLp hνTop hη c ht
  have hm := (TaggedMomentContinuity.actual_disk_moments hq e hTop hsupport hM hL target
    hνTop hcν hInit1 hInitq hc hη htn ht (φ := fun x : Plane ↦ x) continuous_id).2.2
  have hv := (TaggedVelocityContinuity.actual_disk_means hq e hTop hsupport hM hL target
    hνTop hcν hInit1 hInitq hc hη htn ht).2.2.2.2
  refine ⟨Bn,B,hBn,hB,hBne,hBe,hBnd,hBd,?_,?_⟩
  · exact (hm.congr (Eventually.of_forall (fun n t htt ↦ (hBne n t htt).symm))).congr_right
      (fun t htt ↦ (hBe t htt).symm)
  · exact (hv.congr (Eventually.of_forall (fun n t htt ↦ (hBnd n t htt).deriv.symm))).congr_right
      (fun t htt ↦ (hBd t htt).deriv.symm)

/-- A fixed actual C1 section and its genuine transverse limiting centroid jet. -/
theorem actual_crossings {H : Plane → ℝ} (hH : ContDiff ℝ 1 H) {t : ℝ}
    (htt : t ∈ Ioo (0 : ℝ) 1) (hz : H (∫ x, μ t x • x) = 0)
    (hd : fderiv ℝ H (∫ x, μ t x • x) (∫ x, μ t x • target.velocity t x) ≠ 0) :
    ∃ l u : ℝ, 0 < l ∧ l < t ∧ t < u ∧ u < 1 ∧
      (∀ᶠ n in atTop, ∃! s : ℝ, s ∈ Icc l u ∧ H (∫ x, μn n s x • x) = 0) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, r n ∈ Icc l u ∧ H (∫ x, μn n (r n) x • x) = 0) →
        Tendsto r atTop (𝓝 t) := by
  obtain ⟨Bn,B,hBn,hB,hBne,hBe,hBnd,hBd,hF,hD⟩ := actual_centroid_extensions
    hq e hTop hsupport hM hL target hνTop hcν hInit1 hInitq hc hη htn ht
  have hjet : deriv (H ∘ B) t =
      fderiv ℝ H (∫ x, μ t x • x) (∫ x, μ t x • target.velocity t x) := by
    rw [deriv_section hB hH,hBe t (Ioo_subset_Icc_self htt),(hBd t (Ioo_subset_Icc_self htt)).deriv]
  obtain ⟨hval,hder⟩ := uniform_section hBn hB hH hF hD
  obtain ⟨l,u,hl,hlt,htu,hu,hr,hconv⟩ := TransverseCrossing.of_deriv_ne_zero
    (fun n ↦ hH.comp (hBn n)) (hH.comp hB) htt
    (by change H (B t) = 0; rw [hBe t (Ioo_subset_Icc_self htt)]; exact hz)
    (by rwa [hjet]) hval hder
  have hsub : Icc l u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hl.le hu.le
  refine ⟨l,u,hl,hlt,htu,hu,?_,?_⟩
  · filter_upwards [hr] with n hn
    obtain ⟨s,hs,hunique⟩ := hn
    refine ⟨s,⟨hs.1,?_⟩,?_⟩
    · rw [←hBne n s (hsub hs.1)]
      exact hs.2
    · intro v hv
      apply hunique v
      refine ⟨hv.1,?_⟩
      change H (Bn n v) = 0
      rw [hBne n v (hsub hv.1)]
      exact hv.2
  · intro r hrn
    apply hconv r
    filter_upwards [hrn] with n hn
    refine ⟨hn.1,?_⟩
    change H (Bn n (r n)) = 0
    rw [hBne n (r n) (hsub hn.1)]
    exact hn.2

end Actual
end EulerLean.Euler.TaggedTransverseCrossing
