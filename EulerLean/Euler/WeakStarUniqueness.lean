import EulerLean.Euler.UniformCanonicalTopConvergence
import EulerLean.Euler.CanonicalWeakVelocityIdentification
import EulerLean.Euler.UniformLpWeakStar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Genuine weak-star vorticity uniqueness after strong selected convergence

Source PDF64–67, identification of ANY preceding weak vorticity limit in
Lemma6.5. Time-indicator Bochner L1 tests first identify set integrals of each
fixed spatial Lq-prime pairing. Primary integrable-function uniqueness gives
AE-time pairing equality. ONE countable dense sequence of spatial Lq-prime
classes is intersected before fixing time; continuity of the genuine Holder
pairing then gives ALL spatial tests. Primary smooth-compact distribution
separation proves spatial AE equality. No carrier, canonicality, desired
vorticity identity, strong candidate path or uniform bound is an input.

The weak-star premise has its usual explicit test meaning: every genuine
Bochner L1_t(Lq-prime) test has an ACTUALLY integrable scalar time pairing
with the candidate, and the original selected pairings converge to it.
Candidate q membership is required only AE in time. Genuine AE-time spatial
tested integrability follows by Holder; arbitrary null time slices are never
promoted to strong regularity. No joint measurability of arbitrary Lp
coercions or uncountable intersection of spatial test null sets is assumed.

The final real-q theorem derives all conjugacy, finite-exponent, Banach and
separability guards. Genuine joint AE measurability of the original strong
limit and candidate permits measurable-modification reverse Fubini only
AFTER AE-time section equality is proved. The selected sequence and both
specified representatives remain unchanged. This is standard analytic
weak-star uniqueness, not a compactness or rough-flow existence oracle.
-/

noncomputable section
namespace EulerLean.Euler.WeakStarUniqueness
open Set Filter MeasureTheory Compactness
open scoped ENNReal Topology

section Generic
variable {q r:ℝ≥0∞} [Fact (1≤q)] [Fact (1≤r)] [ENNReal.HolderConjugate r q]
local notation "μt" => (Measure.restrict (volume:Measure ℝ) (Icc (0:ℝ) 1))

omit [Fact (1≤r)] in
lemma integral_indicator_test (s:Set ℝ) (hs:MeasurableSet s)
    (g:Lp ℝ r (volume:Measure Plane)) (f:ℝ→Plane→ℝ) :
    (∫t,∫x,(s.indicator (fun _↦g) t) x*f t x ∂volume ∂μt)=
      ∫t in s,∫x,g x*f t x ∂volume ∂μt := by
  rw [←integral_indicator hs]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ht:t∈s
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ r (volume:Measure Plane)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]

omit [Fact (1≤q)] [Fact (1≤r)] in
lemma ae_integrable_test {W:ℝ→Plane→ℝ}
    (hWq:∀ᵐ t ∂μt,MemLp (W t) q volume) (H:ℝ→Lp ℝ r (volume:Measure Plane)) :
    ∀ᵐ t ∂μt,Integrable (fun x↦H t x*W t x) volume :=
  hWq.mono fun t ht↦(Lp.memLp (H t)).integrable_mul ht

lemma ae_pairing_eq {fn:ℕ→ℝ→Plane→ℝ} {f W:ℝ→Plane→ℝ} {hq:1≤q}
    (hStrong:UniformStrongLpConvergence fn f q hq volume)
    (hWeak:∀H:ℝ→Lp ℝ r (volume:Measure Plane),Integrable H μt →
      Integrable (fun t↦∫x,H t x*W t x) μt ∧
      Tendsto (fun n↦∫t,∫x,H t x*fn n t x ∂volume ∂μt) atTop
        (𝓝 (∫t,∫x,H t x*W t x ∂volume ∂μt)))
    (g:Lp ℝ r (volume:Measure Plane)) :
    (fun t↦∫x,g x*f t x)=ᵐ[μt](fun t↦∫x,g x*W t x) := by
  have hI:=UniformLpWeakStar.spatial_pairing_tendsto hq Fact.out hStrong (fun _↦g) (integrable_const _)
  have hW:=hWeak (fun _↦g) (integrable_const _)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hI.2.2.2.1 hW.1
  intro s hs hsm
  have hH:Integrable (s.indicator (fun _↦g)) μt:=(integrable_const g).indicator hs
  have hA:=UniformLpWeakStar.spatial_pairing_tendsto hq Fact.out hStrong _ hH
  have hB:=hWeak _ hH
  have he:=tendsto_nhds_unique hA.2.2.2.2 hB.2
  simpa only [integral_indicator_test s hs] using he

lemma pairing_apply (f:Plane→ℝ) (hf:MemLp f q volume) (g:Lp ℝ r (volume:Measure Plane)) :
    (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (volume:Measure Plane) r q g (hf.toLp f)=
      ∫x,g x*f x := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,hx]

omit [Fact (1≤r)] [ENNReal.HolderConjugate r q] in
lemma ae_eq_of_pairing {f W:Plane→ℝ} (hf:MemLp f q volume) (hW:MemLp W q volume)
    (he:∀g:Lp ℝ r (volume:Measure Plane),(∫x,g x*f x)=(∫x,g x*W x)) : f=ᵐ[volume]W := by
  apply ae_eq_of_integral_contDiff_smul_eq (hf.locallyIntegrable Fact.out) (hW.locallyIntegrable Fact.out)
  intro ψ hψ hc
  have hp:MemLp ψ r volume:=hψ.continuous.memLp_of_hasCompactSupport hc
  have heq:=he (hp.toLp ψ)
  have hA:(∫x,(hp.toLp ψ) x*f x)=∫x,ψ x • f x:=by
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    simp only [hx,smul_eq_mul]
  have hB:(∫x,(hp.toLp ψ) x*W x)=∫x,ψ x • W x:=by
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    simp only [hx,smul_eq_mul]
  exact hA.symm.trans (heq.trans hB)

lemma ae_slices_eq [Fact (r≠⊤)] {fn:ℕ→ℝ→Plane→ℝ} {f W:ℝ→Plane→ℝ} {hq:1≤q}
    (hStrong:UniformStrongLpConvergence fn f q hq volume)
    (hWq:∀ᵐ t ∂μt,MemLp (W t) q volume)
    (hWeak:∀H:ℝ→Lp ℝ r (volume:Measure Plane),Integrable H μt →
      Integrable (fun t↦∫x,H t x*W t x) μt ∧
      Tendsto (fun n↦∫t,∫x,H t x*fn n t x ∂volume ∂μt) atTop
        (𝓝 (∫t,∫x,H t x*W t x ∂volume ∂μt))) :
    ∀ᵐ t ∂μt,f t=ᵐ[volume]W t := by
  obtain ⟨g,hg⟩:=TopologicalSpace.exists_dense_seq (Lp ℝ r (volume:Measure Plane))
  have hp (j:ℕ):=(ae_pairing_eq hStrong hWeak (g j))
  filter_upwards [hWq,ae_restrict_mem measurableSet_Icc,ae_all_iff.mpr hp] with t hW ht hpair
  have hf:=hStrong.limit_path.memLp t ht
  let B: Lp ℝ r (volume:Measure Plane) →L[ℝ] Lp ℝ q (volume:Measure Plane) →L[ℝ] ℝ:=
    (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (volume:Measure Plane) r q
  have he : (fun h:Lp ℝ r (volume:Measure Plane)↦B h (hf.toLp (f t)))=
      (fun h:Lp ℝ r (volume:Measure Plane)↦B h (hW.toLp (W t))):=by
    apply hg.equalizer (B.flip (hf.toLp (f t))).continuous (B.flip (hW.toLp (W t))).continuous
    funext j
    simpa only [Function.comp_def,B,ContinuousLinearMap.flip_apply,pairing_apply] using hpair j

  apply ae_eq_of_pairing hf hW
  intro h
  have hh:=congrFun he h
  simpa only [B,pairing_apply] using hh

end Generic
theorem spacetime_eq {q:ℝ} (hq:1<q) {fn:ℕ→ℝ→Plane→ℝ} {f W:ℝ→Plane→ℝ}
    (hStrong:UniformStrongLpConvergence fn f (ENNReal.ofReal q) (one_le_ofReal_of_one_lt hq) volume)
    (hfm:AEStronglyMeasurable (Function.uncurry f) WeakEquation.spacetimeVolume)
    (hWm:AEStronglyMeasurable (Function.uncurry W) WeakEquation.spacetimeVolume)
    (hWq:∀ᵐ t ∂(volume:Measure ℝ).restrict (Icc 0 1),MemLp (W t) (ENNReal.ofReal q) volume)
    (hWeak:by
      let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
        ⟨one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt⟩
      exact ∀H:ℝ→Lp ℝ (ENNReal.ofReal (Real.conjExponent q)) (volume:Measure Plane),
        Integrable H ((volume:Measure ℝ).restrict (Icc 0 1)) →
        Integrable (fun t↦∫x,H t x*W t x) ((volume:Measure ℝ).restrict (Icc 0 1)) ∧
        Tendsto (fun n↦∫t in Icc (0:ℝ) 1,∫x,H t x*fn n t x) atTop
          (𝓝 (∫t in Icc (0:ℝ) 1,∫x,H t x*W t x))) :
    Function.uncurry f=ᵐ[WeakEquation.spacetimeVolume]Function.uncurry W := by
  let :Fact (1≤ENNReal.ofReal q):=⟨one_le_ofReal_of_one_lt hq⟩
  let :Fact (1≤ENNReal.ofReal (Real.conjExponent q)):=
    ⟨one_le_ofReal_of_one_lt (Real.HolderConjugate.conjExponent hq).symm.lt⟩
  let :Fact (ENNReal.ofReal (Real.conjExponent q)≠⊤):=⟨ENNReal.ofReal_ne_top⟩
  let :ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q):=
    (Real.HolderConjugate.conjExponent hq).symm.ennrealOfReal
  have hs:=ae_slices_eq hStrong hWq hWeak
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod] at hfm hWm ⊢
  apply CanonicalWeakVelocityIdentification.ae_eq_of_ae_slices hfm hWm
  exact hs.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

end EulerLean.Euler.WeakStarUniqueness
