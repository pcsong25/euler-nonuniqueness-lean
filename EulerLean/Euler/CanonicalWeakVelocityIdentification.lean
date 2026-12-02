import EulerLean.Foundation.SpacetimeConvolutionOperator
import EulerLean.Foundation.LocalLpRestriction
import EulerLean.Euler.CanonicalWeakSpatialConvolution
import EulerLean.Euler.LocalSpacetimeVelocityConvergence

/-!
# The SAME strong velocity limit is canonical for the actual weak vorticity

Source PDF65, the canonical-identification passage in Lemma6.3. The actual
spatial averaging CLM is genuinely restricted to each observation ball,
retaining the specified physical spacetime measure through the PRIMARY
measure-preserving identity pullback, with no dependent operator cast. Quotient representatives
are changed only through genuine product-measure AE identities. Actual finite
Euler support and canonical integrability identify its images with the
ORIGINAL finite velocity classes.

Actual uniform strong time convergence gives genuine strong local spacetime
L2 convergence. Primary real Riesz weak pairings of the SAME weak vorticity
therefore identify the restricted average with that SAME velocity class, by
uniqueness of ALL inner pairings. Its already proved canonical singular
integral identity then gives the AE-time spatial canonical identity. A
countable ball cover retains ONE good time set before whole-plane AE points.

No canonical identity, weak-convolution pairing, limiting support, PDE or new
subsequence/representative is assumed. The time conclusion here is AE, NOT
every time; strong limiting vorticity/transport and full Definition1.1 still
require the actual limiting flow construction and endpoint assembly.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalWeakVelocityIdentification
open Set Filter MeasureTheory Measure BoundedEulerTimeAverages CanonicalLocalTimeCompactness
open scoped ENNReal Topology

theorem identity_preserves {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume) :
    MeasurePreserving (id : ℝ×Plane → ℝ×Plane) (timeMeasure.prod volume) κ :=
  ⟨measurable_id, by rw [Measure.map_id,hκ]⟩

def localizedOperator {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (r : ℝ) {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume) :
    Lp ℝ 2 κ →L[ℝ] Lp Plane 2 (LocalSpacetimeVelocityConvergence.localMeasure r) :=
  (LocalLpRestriction.restrict (Measure.prod_mono le_rfl Measure.restrict_le_self)).comp
    ((SpacetimeConvolutionOperator.operator hk hi).comp
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id (identity_preserves hκ)).toContinuousLinearMap)

theorem coeFn_localizedOperator {k : Plane → Plane} (hk : StronglyMeasurable k)
    (hi : Integrable k volume) (r : ℝ) {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume)
    (f : Lp ℝ 2 κ) :
    localizedOperator hk hi r hκ f =ᵐ[LocalSpacetimeVelocityConvergence.localMeasure r]
      SpacetimeSpatialConvolution.convolve k (f:ℝ×Plane → ℝ) := by
  let C := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ id (identity_preserves hκ)
  have hC : (C f:ℝ×Plane → ℝ)=ᵐ[timeMeasure.prod volume] f :=
    Lp.coeFn_compMeasurePreserving f (identity_preserves hκ)
  have hc : SpacetimeSpatialConvolution.convolve k (C f:ℝ×Plane → ℝ)=ᵐ[timeMeasure.prod volume]
      SpacetimeSpatialConvolution.convolve k (f:ℝ×Plane → ℝ) := by
    filter_upwards [SpacetimeConvolutionOperator.shifted_ae hC] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with y hy
    rw [hy]
  exact (LocalLpRestriction.coeFn_restrict
    (Measure.prod_mono le_rfl Measure.restrict_le_self) _).trans
    (((SpacetimeConvolutionOperator.coeFn_operator hk hi (C f)).trans hc).filter_mono
      (ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)))

theorem convolve_congr_ae {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume)
    {f g : ℝ×Plane → ℝ} (h : f =ᵐ[κ] g) (k : Plane → Plane) :
    SpacetimeSpatialConvolution.convolve k f =ᵐ[κ] SpacetimeSpatialConvolution.convolve k g := by
  subst κ
  filter_upwards [SpacetimeConvolutionOperator.shifted_ae h] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  rw [hy]

theorem ae_eq_of_ae_slices {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure Plane} [SFinite ν] {f g : ℝ×Plane → E}
    (hf : AEStronglyMeasurable f (timeMeasure.prod ν))
    (hg : AEStronglyMeasurable g (timeMeasure.prod ν))
    (he : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂ν, f (t,x)=g (t,x)) : f=ᵐ[timeMeasure.prod ν] g := by
  have hfe := hf.ae_eq_mk
  have hge := hg.ae_eq_mk
  have hme : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂ν, hf.mk f (t,x)=hg.mk g (t,x) := by
    filter_upwards [he,ae_ae_of_ae_prod hfe,ae_ae_of_ae_prod hge] with t ht hft hgt
    filter_upwards [ht,hft,hgt] with x hx hfx hgx
    exact hfx.symm.trans (hx.trans hgx)
  have hp : hf.mk f=ᵐ[timeMeasure.prod ν] hg.mk g :=
    (ae_prod_iff_ae_ae (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable)).mpr hme
  exact hfe.trans (hp.trans hge.symm)

theorem localized_eq_toLp {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (r : ℝ) {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume)
    (F : Lp ℝ 2 κ) {f : ℝ×Plane → ℝ} (hF : (F:ℝ×Plane → ℝ)=ᵐ[κ] f)
    {g : ℝ×Plane → Plane} (hg : MemLp g 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hs : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume.restrict (Metric.ball (0:Plane) r),
      SpacetimeSpatialConvolution.convolve k f (t,x)=g (t,x)) :
    localizedOperator hk hi r hκ F=hg.toLp g := by
  have hle : LocalSpacetimeVelocityConvergence.localMeasure r≤κ := by
    rw [hκ]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hrep := (coeFn_localizedOperator hk hi r hκ F).trans
    ((convolve_congr_ae hκ hF k).filter_mono (ae_mono hle))
  have he : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume.restrict (Metric.ball (0:Plane) r),
      localizedOperator hk hi r hκ F (t,x)=g (t,x) := by
    filter_upwards [ae_ae_of_ae_prod hrep,hs] with t ht hts
    filter_upwards [ht,hts] with x hx hxs
    exact hx.trans hxs
  apply Lp.ext
  exact (ae_eq_of_ae_slices (Lp.aestronglyMeasurable _) hg.aestronglyMeasurable he).trans hg.coeFn_toLp.symm

theorem strong_image_unique {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : H →L[ℝ] G) {x : ℕ → H} {w : H} {y : ℕ → G} {v : G}
    (hw : ∀ f, Tendsto (fun n => inner ℝ (x n) f) atTop (𝓝 (inner ℝ w f)))
    (hy : Tendsto y atTop (𝓝 v)) (he : ∀ n,T (x n)=y n) : T w=v := by
  apply ext_inner_right ℝ
  intro g
  have hweak := SpacetimeConvolutionOperator.weak_inner_map T hw g
  have hs := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x:=g))
  exact tendsto_nhds_unique (by simpa only [he] using hweak) hs

theorem toLp_tendsto_of_diffnorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hc : Tendsto (fun n => (eLpNorm (fun z => f n z-g z) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (n : ℕ) : ‖(hf n).toLp (f n)-hg.toLp g‖=
      (eLpNorm (fun z => f n z-g z) 2 μ).toReal := by
    rw [← MemLp.toLp_sub,Lp.norm_toLp]
    rfl
  simpa only [he] using hc

theorem localized_limit_eq {k : Plane → Plane} (hk : StronglyMeasurable k) (hi : Integrable k volume)
    (r : ℝ) {κ : Measure (ℝ×Plane)} (hκ : κ=timeMeasure.prod volume)
    {F : ℕ → Lp ℝ 2 κ} {w : Lp ℝ 2 κ} {f : ℕ → ℝ×Plane → Plane} {g : ℝ×Plane → Plane}
    (hf : ∀ n,MemLp (f n) 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hg : MemLp g 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hc : Tendsto (fun n => (eLpNorm (fun z => f n z-g z) 2
      (LocalSpacetimeVelocityConvergence.localMeasure r)).toReal) atTop (𝓝 0))
    (hw : ∀ v,Tendsto (fun n => inner ℝ (F n) v) atTop (𝓝 (inner ℝ w v)))
    (he : ∀ n,localizedOperator hk hi r hκ (F n)=(hf n).toLp (f n)) :
    g=ᵐ[LocalSpacetimeVelocityConvergence.localMeasure r]
      SpacetimeSpatialConvolution.convolve k (w:ℝ×Plane → ℝ) := by
  have hclass : localizedOperator hk hi r hκ w=hg.toLp g :=
    strong_image_unique _ hw (toLp_tendsto_of_diffnorm hf hg hc) he
  have hr := coeFn_localizedOperator hk hi r hκ w
  rw [hclass] at hr
  exact hg.coeFn_toLp.symm.trans hr

section Family
variable {q M R r : ℝ} (hq : 3≤q) {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
  (hs : ∀ n a, a∉Metric.closedBall (0:Plane) R → w₀ n a=0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R,Plane)}
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal+
    (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal≤M)

include hq h1 hTop hs hX hM in
theorem finite_operator_eq_field (n : ℕ)
    (hf : MemLp (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n))) 2
      (LocalSpacetimeVelocityConvergence.localMeasure r)) :
    localizedOperator
      (TruncatedCanonicalConvolution.stronglyMeasurable_cutoff
        (r+max (BoundedEulerSupport.supportRadius q M R) 0+1))
      (TruncatedCanonicalConvolution.integrable_cutoff
        (r+max (BoundedEulerSupport.supportRadius q M R) 0+1)) r
      Flow.spacetimeVolume_eq_restrictedTime_prod
      (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) =
        hf.toLp (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n))) := by
  apply localized_eq_toLp _ _ r Flow.spacetimeVolume_eq_restrictedTime_prod
    (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n))
    (SpacetimeVorticityL2.memLp_and_norm_le_initial (h1 n) (hTop n) (hs n) (hX n)).1.coeFn_toLp hf
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htc := Ioo_subset_Icc_self ht
  have hcar := BoundedEulerSupport.support_of_initial_lq_bound
    (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2<q) (hM n) t htc
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he := TruncatedCanonicalConvolution.canonical_eq (by linarith : 2<q)
    (BoundedEulerTransport.memLp_vorticity (h1 n) (hTop n) (hs n) (hX n) 1 t htc)
    (BoundedEulerTransport.memLp_vorticity (h1 n) (hTop n) (hs n) (hX n) (ENNReal.ofReal q) t htc)
    hcar hx
  exact he.2.symm.trans
    (BoundedEulerTransport.field_eq_canonicalVelocity (h1 n) (hTop n) (hs n) (hX n) t htc x).symm

include hq h1 hTop hs hX hM in
theorem velocity_eq_average_of_spacetime {u : ℝ → Plane → Plane}
    (hf : ∀ n,MemLp (Function.uncurry (BoundedEulerFlow.field (w₀ n) R (X n))) 2
      (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hg : MemLp (Function.uncurry u) 2 (LocalSpacetimeVelocityConvergence.localMeasure r))
    (hc : Tendsto (fun n => (eLpNorm (fun z:ℝ×Plane =>
      BoundedEulerFlow.field (w₀ n) R (X n) z.1 z.2-u z.1 z.2) 2
      (LocalSpacetimeVelocityConvergence.localMeasure r)).toReal) atTop (𝓝 0))
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hw : ∀ f,Tendsto (fun n => inner ℝ
      (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    Function.uncurry u =ᵐ[LocalSpacetimeVelocityConvergence.localMeasure r]
      SpacetimeSpatialConvolution.convolve (TruncatedCanonicalConvolution.cutoff
        (r+max (BoundedEulerSupport.supportRadius q M R) 0+1)) (w:ℝ×Plane → ℝ) := by
  exact localized_limit_eq _ _ r Flow.spacetimeVolume_eq_restrictedTime_prod
    hf hg hc hw (fun n => finite_operator_eq_field hq h1 hTop hs hX hM n (hf n))

include hq h1 hTop hs hX hM in
theorem velocity_eq_average {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u)) (hr : 0<r)
    (hconv : TendstoUniformly
      (fun n (t : Time) => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hw : ∀ f, Tendsto (fun n => inner ℝ
      (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    Function.uncurry u =ᵐ[LocalSpacetimeVelocityConvergence.localMeasure r]
      SpacetimeSpatialConvolution.convolve (TruncatedCanonicalConvolution.cutoff
        (r+max (BoundedEulerSupport.supportRadius q M R) 0+1)) (w:ℝ×Plane → ℝ) := by
  obtain ⟨hf,hg,hc⟩ := LocalSpacetimeVelocityConvergence.constructed_spacetime_convergence
    h1 hTop hs hX hu hum hr hconv
  exact velocity_eq_average_of_spacetime hq h1 hTop hs hX hM hf hg hc hw

include hq h1 hTop hs hX hM in
theorem canonical_on_ball {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u)) (hr : 0<r)
    (hconv : TendstoUniformly
      (fun n (t : Time) => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hw : ∀ f, Tendsto (fun n => inner ℝ
      (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂volume.restrict (Metric.ball (0:Plane) r),
      u t x=canonicalVelocity (fun y => w (t,y)) x := by
  have hfield := velocity_eq_average hq h1 hTop hs hX hM hu hum hr hconv hw
  have havg := (CanonicalWeakSpatialConvolution.actual_limit_average (r := r) hq w₀ h1 hTop hs X hX hM hw).2
  filter_upwards [ae_ae_of_ae_prod hfield,havg] with t ht htavg
  filter_upwards [ht,ae_restrict_mem measurableSet_ball] with x hx hxr
  exact hx.trans (htavg x hxr).2.symm

include hq h1 hTop hs hX hM in
theorem canonical_ae {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
    (hum : StronglyMeasurable (Function.uncurry u))
    (hconv : ∀ (r : ℝ) (hr : 0<r), TendstoUniformly
      (fun n (t : Time) => fieldClass (h1 n) (hTop n) (hs n) (hX n) r hr t)
      (fun t : Time => ((hu r hr).memLp t t.2).toLp (u t)) atTop)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hw : ∀ f, Tendsto (fun n => inner ℝ
      (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f) atTop (𝓝 (inner ℝ w f))) :
    ∀ᵐ t ∂timeMeasure, u t =ᵐ[volume] canonicalVelocity (fun y => w (t,y)) := by
  have hlocal (k : ℕ) : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂(volume:Measure Plane),
      x∈Metric.ball (0:Plane) ((k:ℝ)+1) → u t x=canonicalVelocity (fun y => w (t,y)) x := by
    have h := canonical_on_ball hq h1 hTop hs hX hM hu hum
      (r := (k:ℝ)+1) (by positivity) (hconv _ (by positivity)) hw
    exact h.mono (fun _ ht => (ae_restrict_iff' measurableSet_ball).mp ht)
  filter_upwards [ae_all_iff.mpr hlocal] with t ht
  filter_upwards [ae_all_iff.mpr ht] with x hx
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  apply hx k
  rw [Metric.mem_ball,dist_zero_right]
  linarith

end Family
end EulerLean.Euler.CanonicalWeakVelocityIdentification
