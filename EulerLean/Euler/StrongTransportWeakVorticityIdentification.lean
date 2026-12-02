import EulerLean.Euler.StrongTransportCanonicalIdentification
import EulerLean.Euler.LocalSpacetimeVelocityConvergence
import EulerLean.Euler.SpacetimeVorticityL2

/-!
# The same weak spacetime vorticity is the strong transported limit

Source PDF66-67. The actual common finite-q carrier of the finite Euler
vorticities passes to their strong L1 limit separately at EVERY closed time.
Finite-carrier interpolation therefore gives actual uniform strong L2 paths.
The already proved RAW product-Tonelli theorem gives genuine spacetime L2
membership and strong convergence of the ORIGINAL spacetime classes. Hilbert
weak/strong uniqueness then identifies the SAME previously chosen weak class.
No timewise weak convergence, AE pointwise sequence, spacetime convergence,
limit support or desired class identity is supplied.

For the literal inverse composition nu(Y(t,x)), joint AE measurability is
derived from the actual measurable skew MP map and initial AE measurability;
no continuous inverse or limiting flow is required. The final theorem retains
that SAME nu, Y and weak class, including the actual spacetime-AE equality.
It does not assert every-time equality of arbitrary chosen weak-class slices;
the every-time representative is the genuine strong transported function.
Velocity, pressure, index sequence and their already proved PDE identities
are unchanged. No full manuscript compactness theorem is claimed here.
-/

noncomputable section
namespace EulerLean.Euler.StrongTransportWeakVorticityIdentification
open Set Filter MeasureTheory BoundedEulerTimeAverages Compactness
open scoped ENNReal Topology

theorem aestronglyMeasurable_inverse_composition {ν : Plane → ℝ}
    (hν : AEStronglyMeasurable ν volume) {Y : ℝ → Plane → Plane}
    (hYm : StronglyMeasurable (Function.uncurry Y))
    (hYMP : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (Y t) volume volume) :
    AEStronglyMeasurable (fun p : ℝ × Plane => ν (Y p.1 p.2)) WeakEquation.spacetimeVolume := by
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
  have hMP : ∀ᵐ t ∂timeMeasure, MeasurePreserving (Y t) volume volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hYMP t (Ioo_subset_Icc_self ht)
  have hskew : MeasurePreserving (fun p : ℝ × Plane => (p.1, Y p.1 p.2))
      (timeMeasure.prod volume) (timeMeasure.prod volume) :=
    (MeasurePreserving.id timeMeasure).skew_product hYm.measurable (hMP.mono fun _ ht => ht.map_eq)
  exact hν.comp_snd.comp_quasiMeasurePreserving hskew.quasiMeasurePreserving

section Family
variable {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
  (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
    (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
  {hq₁ : 1 ≤ ENNReal.ofReal q} {Ω : ℝ → Plane → ℝ}
  (hω1 : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n)) Ω 1 le_rfl volume)
  (hωq : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n)) Ω
    (ENNReal.ofReal q) hq₁ volume)

include hq h1 hTop hs hX hM hω1 in
theorem support_every_time : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
    x ∉ Metric.closedBall (0 : Plane) (BoundedEulerSupport.supportRadius q M R) → Ω t x = 0 := by
  intro t ht
  exact (hω1.at_time ht).ae_zero_outside_of_common_support Metric.isClosed_closedBall.measurableSet
    (fun n => BoundedEulerSupport.support_of_initial_lq_bound (h1 n) (hTop n) (hs n) (hX n)
      (by linarith : 2 < q) (hM n) t ht)

include hq h1 hTop hs hX hM hω1 hωq in
theorem uniformStrongLp_two :
    UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n)) Ω
      2 (by norm_num) volume := by
  apply hωq.mono_exponent_of_ae_zero_outside (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ q)) ENNReal.ofReal_ne_top
    Metric.isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne
    (fun n t ht => BoundedEulerSupport.support_of_initial_lq_bound
      (h1 n) (hTop n) (hs n) (hX n) (by linarith : 2 < q) (hM n) t ht)
    (support_every_time hq h1 hTop hs hX hM hω1)

include hq h1 hTop hs hX hM hω1 hωq in
theorem spacetime_convergence (hΩm : AEStronglyMeasurable (Function.uncurry Ω) WeakEquation.spacetimeVolume) :
    ∃ hΩ : MemLp (Function.uncurry Ω) 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n))
        atTop (𝓝 (hΩ.toLp (Function.uncurry Ω))) := by
  have htwo := uniformStrongLp_two hq h1 hTop hs hX hM hω1 hωq
  have hfm (n : ℕ) : AEStronglyMeasurable
      (Function.uncurry (BoundedEulerTransport.vorticity (w₀ n) R (X n))) (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact BoundedEulerTransport.vorticity_measurable (h1 n) (hTop n) (hs n) (hX n)
  have hΩmp : AEStronglyMeasurable (Function.uncurry Ω) (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact hΩm
  obtain ⟨hf, hg, hc⟩ := LocalSpacetimeVelocityConvergence.spacetime_convergence_of_uniform
    htwo.sequence_path htwo.limit_path hfm hΩmp htwo.tendstoUniformly
  have hg' : MemLp (Function.uncurry Ω) 2 WeakEquation.spacetimeVolume := by
    rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact hg
  refine ⟨hg', tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have he (n : ℕ) :
      ‖SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n) - hg'.toLp (Function.uncurry Ω)‖ =
        (eLpNorm (fun p : ℝ × Plane => BoundedEulerTransport.vorticity (w₀ n) R (X n) p.1 p.2 - Ω p.1 p.2)
          2 (timeMeasure.prod volume)).toReal := by
    rw [SpacetimeVorticityL2.spacetimeClass, ← MemLp.toLp_sub, Lp.norm_toLp,
      Flow.spacetimeVolume_eq_restrictedTime_prod]
    rfl
  simpa only [he] using hc

include hq h1 hTop hs hX hM hω1 hωq in
theorem weak_class_eq (hΩm : AEStronglyMeasurable (Function.uncurry Ω) WeakEquation.spacetimeVolume)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f)
        atTop (𝓝 (inner ℝ w f))) :
    ∃ hΩ : MemLp (Function.uncurry Ω) 2 WeakEquation.spacetimeVolume,
      w = hΩ.toLp (Function.uncurry Ω) ∧
        (w : ℝ × Plane → ℝ) =ᵐ[WeakEquation.spacetimeVolume] Function.uncurry Ω := by
  obtain ⟨hΩ, hc⟩ := spacetime_convergence hq h1 hTop hs hX hM hω1 hωq hΩm
  have he : w = hΩ.toLp (Function.uncurry Ω) := by
    apply ext_inner_right ℝ
    intro f
    exact tendsto_nhds_unique (hweak f) (hc.inner (𝕜 := ℝ) (tendsto_const_nhds (x := f)))
  exact ⟨hΩ, he, he ▸ hΩ.coeFn_toLp⟩

end Family

theorem weak_class_eq_inverse_composition {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
    (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
    (hs : ∀ n x, x ∉ Metric.closedBall (0 : Plane) R → w₀ n x = 0)
    {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
    (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
    (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
      (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
    {ν : Plane → ℝ} (hν : AEStronglyMeasurable ν volume) {Y : ℝ → Plane → Plane}
    (hYm : StronglyMeasurable (Function.uncurry Y))
    (hYMP : ∀ t ∈ Icc (0 : ℝ) 1, MeasurePreserving (Y t) volume volume)
    {hq₁ : 1 ≤ ENNReal.ofReal q}
    (hω1 : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
      (fun t => ν ∘ Y t) 1 le_rfl volume)
    (hωq : UniformStrongLpConvergence (fun n => BoundedEulerTransport.vorticity (w₀ n) R (X n))
      (fun t => ν ∘ Y t) (ENNReal.ofReal q) hq₁ volume)
    {w : Lp ℝ 2 WeakEquation.spacetimeVolume}
    (hweak : ∀ f : Lp ℝ 2 WeakEquation.spacetimeVolume,
      Tendsto (fun n => inner ℝ (SpacetimeVorticityL2.spacetimeClass (h1 n) (hTop n) (hs n) (hX n)) f)
        atTop (𝓝 (inner ℝ w f))) :
    ∃ hΩ : MemLp (fun p : ℝ × Plane => ν (Y p.1 p.2)) 2 WeakEquation.spacetimeVolume,
      w = hΩ.toLp (fun p : ℝ × Plane => ν (Y p.1 p.2)) ∧
        (w : ℝ × Plane → ℝ) =ᵐ[WeakEquation.spacetimeVolume] (fun p : ℝ × Plane => ν (Y p.1 p.2)) :=
  weak_class_eq hq h1 hTop hs hX hM hω1 hωq
    (aestronglyMeasurable_inverse_composition hν hYm hYMP) hweak

end EulerLean.Euler.StrongTransportWeakVorticityIdentification
