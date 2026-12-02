import EulerLean.Euler.FixedObservableLimit
import Mathlib.MeasureTheory.Function.Holder

/-!
# Explicit weak-star L-infinity-time/Lq convergence from actual strong paths

Source PDF64-67, the stated weak-star vorticity meaning in Lemma6.3. The final
real-q theorem quantifies over EVERY genuine Bochner-integrable
H : Real -> L^{q′}(Plane), q′=conjExponent(q), on the physical closed interval.
Primary Holder lpPairing is the actual spatial multiplication integral.
Genuine spatial tested integrability holds at EVERY physical time; actual
integrability of the scalar time pairings precedes the limiting identity.

A proved complete-Banach bilinear test lemma first obtains each true tested
Bochner integral from actual uniform bounds and H in L1, then controls its
difference by uniform convergence. The actual strong paths supply continuity,
measurability and boundedness on compact physical time; no norm bound or
pairing convergence is assumed. Positive finite real q and its conjugate
supply every Banach/Hölder guard in the final theorem.

The same original representative fn/f is retained in the actual iterated
spatial/time integrals. No joint measurability of arbitrary selected Lp
coercions is asserted or used: the scalar time pairing is genuinely
integrable through the proved CLM identity. This is the standard explicit
L1_t(L^{q′}) test meaning of weak-star convergence. The actual Euler family
must supply the strong convergence separately; no general Sobolev flow or
new subsequence/representative is claimed here.
-/

noncomputable section
namespace EulerLean.Compactness.UniformLpWeakStar
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem bilinear_test_tendsto {α E F G:Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ:Measure α} (B:E→L[ℝ]F→L[ℝ]G) {H:α→E} (hH:Integrable H μ)
    {fn:ℕ→α→F} {f:α→F}
    (hnm:∀n,AEStronglyMeasurable (fn n) μ) (hfm:AEStronglyMeasurable f μ)
    (hnb:∀n,∃K:ℝ,∀t,‖fn n t‖≤K) (hfb:∃K:ℝ,∀t,‖f t‖≤K)
    (hconv:TendstoUniformly fn f atTop) :
    (∀n,Integrable (fun t↦B (H t) (fn n t)) μ) ∧
      Integrable (fun t↦B (H t) (f t)) μ ∧
      Tendsto (fun n↦∫t,B (H t) (fn n t) ∂μ) atTop (𝓝 (∫t,B (H t) (f t) ∂μ)) := by
  have hIn (n:ℕ):Integrable (fun t↦B (H t) (fn n t)) μ:=by
    obtain ⟨K,hK⟩:=hnb n
    exact B.integrable_of_bilin_of_bdd_right K hH (hnm n) (Eventually.of_forall hK)
  have hIf:Integrable (fun t↦B (H t) (f t)) μ:=by
    obtain ⟨K,hK⟩:=hfb
    exact B.integrable_of_bilin_of_bdd_right K hH hfm (Eventually.of_forall hK)
  have hD (n:ℕ):Integrable (fun t↦B (H t) (fn n t-f t)) μ:=by
    exact ((hIn n).sub hIf).congr (Eventually.of_forall (fun t↦((B (H t)).map_sub _ _).symm))
  have he (n:ℕ):(∫t,B (H t) (fn n t) ∂μ)-(∫t,B (H t) (f t) ∂μ)=
      ∫t,B (H t) (fn n t-f t) ∂μ:=by
    rw [← integral_sub (hIn n) hIf]
    exact integral_congr_ae (Eventually.of_forall fun t↦((B (H t)).map_sub _ _).symm)
  refine ⟨hIn,hIf,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let C:ℝ:=‖B‖*(∫t,‖H t‖ ∂μ)
  have hC:0≤C:=mul_nonneg (norm_nonneg B) (integral_nonneg fun _↦norm_nonneg _)
  let δ:ℝ:=ε/(C+1)
  have hδ:0<δ:=div_pos hε (by positivity)
  filter_upwards [(Metric.tendstoUniformly_iff.mp hconv) δ hδ] with n hn
  rw [dist_eq_norm,he]
  have hbound:∀t,‖B (H t) (fn n t-f t)‖≤(‖B‖*δ)*‖H t‖:=by
    intro t
    have ht:‖fn n t-f t‖≤δ:=by simpa only [dist_eq_norm,norm_sub_rev] using (hn t).le
    calc
      _ ≤ ‖B‖*‖H t‖*‖fn n t-f t‖:=B.le_opNorm₂ _ _
      _ ≤ ‖B‖*‖H t‖*δ:=mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg B) (norm_nonneg (H t)))
      _ = _:=by ring
  calc
    _ ≤ ∫t,‖B (H t) (fn n t-f t)‖ ∂μ:=norm_integral_le_integral_norm _
    _ ≤ ∫t,(‖B‖*δ)*‖H t‖ ∂μ:=integral_mono_ae (hD n).norm
      (hH.norm.const_mul _) (Eventually.of_forall hbound)
    _ = δ*C:=by rw [integral_const_mul]; dsimp only [C]; ring
    _ < δ*(C+1):=mul_lt_mul_of_pos_left (lt_add_one C) hδ
    _ = ε:=by dsimp only [δ]; exact div_mul_cancel₀ _ (by positivity)

def classPath {p:ℝ≥0∞} {hp:1≤p} {f:ℝ→Plane→ℝ}
    (hf:Euler.StrongLpPath f p hp volume) (t:ℝ) : Lp ℝ p (volume:Measure Plane) :=
  (hf.memLp (projIcc 0 1 zero_le_one t) (projIcc 0 1 zero_le_one t).property).toLp
    (f (projIcc 0 1 zero_le_one t))

theorem continuous_classPath {p:ℝ≥0∞} [Fact (1≤p)] {hp:1≤p} {f:ℝ→Plane→ℝ}
    (hf:Euler.StrongLpPath f p hp volume) : Continuous (classPath hf) := by
  have : Fact (1≤p):=⟨hp⟩
  exact hf.continuous.comp (continuous_projIcc (h:=zero_le_one))

theorem classPath_bound {p:ℝ≥0∞} [Fact (1≤p)] {hp:1≤p} {f:ℝ→Plane→ℝ}
    (hf:Euler.StrongLpPath f p hp volume) : ∃K:ℝ,∀t,‖classPath hf t‖≤K := by
  have : Fact (1≤p):=⟨hp⟩
  obtain ⟨K,hK⟩:=isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  exact ⟨K,fun t↦hK (projIcc 0 1 zero_le_one t) (mem_univ _)⟩

theorem pairing_tendsto {p r:ℝ≥0∞} [Fact (1≤p)] [Fact (1≤r)] (hp:1≤p) (hr:1≤r) [ENNReal.HolderConjugate r p]
    {fn:ℕ→ℝ→Plane→ℝ} {f:ℝ→Plane→ℝ}
    (h:UniformStrongLpConvergence fn f p hp volume)
    (H:ℝ→Lp ℝ r (volume:Measure Plane))
    (hH:Integrable H ((volume:Measure ℝ).restrict (Icc 0 1))) :
    let B: Lp ℝ r (volume:Measure Plane) →L[ℝ] Lp ℝ p (volume:Measure Plane) →L[ℝ] ℝ:=
      (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (volume:Measure Plane) r p
    (∀n,Integrable (fun t↦B (H t) (classPath (h.sequence_path n) t))
      ((volume:Measure ℝ).restrict (Icc 0 1))) ∧
      Integrable (fun t↦B (H t) (classPath h.limit_path t))
        ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
      Tendsto (fun n↦∫t in Icc (0:ℝ) 1,B (H t) (classPath (h.sequence_path n) t)) atTop
        (𝓝 (∫t in Icc (0:ℝ) 1,B (H t) (classPath h.limit_path t))) := by
  have : Fact (1≤p):=⟨hp⟩
  have : Fact (1≤r):=⟨hr⟩
  exact bilinear_test_tendsto _ hH
    (fun n↦(continuous_classPath (h.sequence_path n)).stronglyMeasurable.aestronglyMeasurable)
    (continuous_classPath h.limit_path).stronglyMeasurable.aestronglyMeasurable
    (fun n↦classPath_bound (h.sequence_path n)) (classPath_bound h.limit_path)
    (h.tendstoUniformly.comp (projIcc 0 1 zero_le_one))


theorem classPath_eq {p:ℝ≥0∞} {hp:1≤p} {f:ℝ→Plane→ℝ}
    (hf:Euler.StrongLpPath f p hp volume) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    classPath hf t=(hf.memLp t ht).toLp (f t) := by
  simp only [classPath,projIcc_of_mem zero_le_one ht]

theorem spatial_pairing_tendsto {p r:ℝ≥0∞} [Fact (1≤p)] [Fact (1≤r)]
    (hp:1≤p) (hr:1≤r) [ENNReal.HolderConjugate r p]
    {fn:ℕ→ℝ→Plane→ℝ} {f:ℝ→Plane→ℝ}
    (h:UniformStrongLpConvergence fn f p hp volume)
    (H:ℝ→Lp ℝ r (volume:Measure Plane))
    (hH:Integrable H ((volume:Measure ℝ).restrict (Icc 0 1))) :
    (∀n t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*fn n t x) volume) ∧
      (∀t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*f t x) volume) ∧
      (∀n,Integrable (fun t↦∫x,H t x*fn n t x)
        ((volume:Measure ℝ).restrict (Icc 0 1))) ∧
      Integrable (fun t↦∫x,H t x*f t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
      Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*fn n t x) atTop
        (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*f t x)) := by
  let B: Lp ℝ r (volume:Measure Plane) →L[ℝ] Lp ℝ p (volume:Measure Plane) →L[ℝ] ℝ:=
    (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (volume:Measure Plane) r p
  have hpI (hf:Euler.StrongLpPath f p hp volume) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      Integrable (fun x↦H t x*f t x) volume:=
    (Lp.memLp (H t)).integrable_mul (hf.memLp t ht)
  have hpE {g:ℝ→Plane→ℝ} (hg:Euler.StrongLpPath g p hp volume) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      B (H t) (classPath hg t)=∫x,H t x*g t x:=by
    rw [classPath_eq hg ht,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hg.memLp t ht).coeFn_toLp] with x hx
    simp only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,hx]
  obtain ⟨hIn,hIf,hc⟩:=pairing_tendsto hp hr h H hH
  have hEn (n:ℕ):(fun t↦B (H t) (classPath (h.sequence_path n) t))=ᵐ[
      (volume:Measure ℝ).restrict (Icc 0 1)](fun t↦∫x,H t x*fn n t x):=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpE (h.sequence_path n) t ht
  have hEf:(fun t↦B (H t) (classPath h.limit_path t))=ᵐ[
      (volume:Measure ℝ).restrict (Icc 0 1)](fun t↦∫x,H t x*f t x):=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpE h.limit_path t ht
  refine ⟨fun n t ht↦(Lp.memLp (H t)).integrable_mul ((h.sequence_path n).memLp t ht),
    hpI h.limit_path,fun n↦(hIn n).congr (hEn n),hIf.congr hEf,?_⟩
  have hc':Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*fn n t x) atTop
      (𝓝 (∫t in Icc (0:ℝ) 1,B (H t) (classPath h.limit_path t))):=
    hc.congr' (Eventually.of_forall fun n↦integral_congr_ae (hEn n))
  rw [integral_congr_ae hEf] at hc'
  exact hc'


theorem weak_star_pairing {q:ℝ} (hq:1<q)
    {fn:ℕ→ℝ→Plane→ℝ} {f:ℝ→Plane→ℝ}
    (h:UniformStrongLpConvergence fn f (ENNReal.ofReal q) (Euler.one_le_ofReal_of_one_lt hq) volume) : by
  let :Fact (1≤ENNReal.ofReal q):=⟨Euler.one_le_ofReal_of_one_lt hq⟩
  let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
    ⟨Euler.one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt⟩
  exact ∀H:ℝ→Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) (volume:Measure Plane),
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 1)) →
    (∀n t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*fn n t x) volume) ∧
      (∀t,t∈Icc (0:ℝ) 1 → Integrable (fun x↦H t x*f t x) volume) ∧
      (∀n,Integrable (fun t↦∫x,H t x*fn n t x)
        ((volume:Measure ℝ).restrict (Icc 0 1))) ∧
      Integrable (fun t↦∫x,H t x*f t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
      Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*fn n t x) atTop
        (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*f t x)) := by
  let hp:1≤ENNReal.ofReal q:=Euler.one_le_ofReal_of_one_lt hq
  let hr:1≤ENNReal.ofReal (Real.conjExponent q):=
    Euler.one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt
  let :Fact (1≤ENNReal.ofReal q):=⟨hp⟩
  let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=⟨hr⟩
  let :ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q):=
    (Real.HolderConjugate.conjExponent hq).symm.ennrealOfReal
  dsimp only
  intro H hH
  exact spatial_pairing_tendsto hp hr h H hH

end EulerLean.Compactness.UniformLpWeakStar
