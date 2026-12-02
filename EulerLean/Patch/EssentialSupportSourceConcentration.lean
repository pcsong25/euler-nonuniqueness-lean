import EulerLean.Patch.RearrangedSourceConcentration

/-!
# True density-measure support in the source open concentration balls

Source: the support conclusions of Lemma 3.2, PDF page24. Almost-everywhere
containment in an open ball alone does NOT exclude its boundary from the
topological support of the actual density measure. A SECOND fixed strict
radius margin gives the genuine essential-support inclusion below.
One larger constant and smaller threshold precede ALL canonical source
data and every nonnegative physical interval. Every current density's
actual measurability follows from its original datum and inverse MP
transport, including at time zero. No current measurability or support
certificate is supplied as a new premise.

All numerical estimates, the AE open carrier and the complete actual ball
chain are retained. This remains the canonical bounded-vorticity application;
the abstract exterior-drift localization and exact named-source contract
remain separate. No named Lemma3.2 claim is made here.
-/

noncomputable section
namespace EulerLean.Patch.EssentialSupportSourceConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem exists_constants {r ell C0 Cinit : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hrl : r ≤ ell / 16) (hC0 : 0 ≤ C0) (hCinit : 0 ≤ Cinit) :
    ∃ η₀ > 0, η₀ < 1 ∧ ∃ C ≥ 1,
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (ω : ℝ → Plane → ℝ)
    (hω1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (hω3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    (hωc1 : Continuous (fun t : Icc (0 : ℝ) T => (hω1 t t.property).toLp (ω t)))
    (hωc3 : by
      let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (hω3 t t.property).toLp (ω t)))
    (hωTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hωM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
    (_hε : ∀ i, ε i ^ 2 = 1) (_hεsum : ∑ i, ε i = 0)
    {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_hμ₀ : ∀ i, AEMeasurable (μ₀ i) volume)
    (_hrearrangement : ∀ i, Measure.map (μ₀ i) volume = Measure.map (DiskDensity.density η) volume)
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    (V : ℝ → Plane → Plane) (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      canonicalVelocity (ω t) x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (_hbudget : SourceRotationBudget.total T r ε μ V Ω ≤ C0),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
        variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
        Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
        0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
        (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
        (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
        C * SupportScale.polynomialRadius η (spre + t) ≤
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) ∧
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r ∧
        Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ⊆
          Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ∧
        Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ⊆
          Metric.ball (centers μ i t) r ∧
        SourceEssentialSupport.essentialSupport (μ i t) ⊆
          Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t))) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) (fun s => canonicalVelocity (ω s)) t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity ε (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  obtain ⟨ηp, hηp, hηp1, Cp, hCp, hPrevious⟩ :=
    RearrangedSourceConcentration.exists_constants (ι := ι) hr hell hrl hC0 hCinit
  let C := 1 + Cp
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp]
  have hCCp : Cp ≤ C := by dsimp only [C]; linarith
  obtain ⟨δ, hδ, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((SupportScale.tendsto_smallPower_zero C).eventually_lt_const hr)
  let η₀ := min ηp (δ / 2)
  refine ⟨η₀, lt_min hηp (half_pos hδ), (min_le_left _ _).trans_lt hηp1, C, hC1, ?_⟩
  intro η T spre hη hηη hT hpre htime ε μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum X Y hflow htransport hμ₀ hrearrangement hinit hinit24 hinitSupport hμ
    hsep V hfield S hS hV hdiv hTube Ω hΩ hbudget
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηδ : η < δ := (hηη.trans_le (min_le_right _ _)).trans (half_lt_self hδ)
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hcap : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r := hSmall ⟨hη, hηδ⟩
  have hresult := hPrevious hη hηp' hT hpre htime ε μ μ₀ ω hω1 hω3 hωc1 hωc3 hωTop hωM
    hε hεsum hflow htransport hμ₀ hrearrangement hinit hinit24 hinitSupport hμ
    hsep V hfield hS hV hdiv hTube hΩ hbudget
  constructor
  · intro t ht i
    have hh := hresult.1 t ht i
    have hpoly : 0 < SupportScale.polynomialRadius η (spre + t) := by
      unfold SupportScale.polynomialRadius
      exact mul_pos (Real.rpow_pos_of_pos hη _)
        (Real.rpow_pos_of_pos (by linarith only [hpre, ht.1] : 0 < 1 + (spre + t)) _)
    have hStrict : Cp * SupportScale.polynomialRadius η (spre + t) <
        C * SupportScale.polynomialRadius η (spre + t) :=
      mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hpoly
    have hPolynomial : C * SupportScale.polynomialRadius η (spre + t) ≤
        C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) :=
      (mul_le_mul_of_nonneg_left
        (SupportScale.polynomialRadius_le hη hη1 (by linarith only [hpre, ht.1])
          (by linarith only [htime, ht.2])) (zero_le_one.trans hC1)).trans_eq (by ring)
    have hsClosed : ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (centers μ i t) (Cp * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0 := by
      filter_upwards [hh.2.2.2.2.2.2.1] with x hx
      exact fun hn => hx (fun hin => hn (Metric.ball_subset_closedBall hin))
    have hback : μ i t =ᵐ[volume] (fun x => μ₀ i (Y t x)) :=
      ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
    have hCurrentMeas : AEStronglyMeasurable (μ i t) volume :=
      ((hμ₀ i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving).congr hback.symm
    have hClosedSupport := SourceEssentialSupport.support_subset_closed hCurrentMeas
      Metric.isClosed_closedBall hsClosed
    have hEssential : SourceEssentialSupport.essentialSupport (μ i t) ⊆
        Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) := by
      intro x hx
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hClosedSupport hx)).trans_lt hStrict)
    refine ⟨hh.1, hh.2.1, hh.2.2.1.trans (mul_le_mul_of_nonneg_right hCCp (sq_nonneg η)),
      hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_right hCCp (by positivity)), ?_, hPolynomial, hcap,
      Metric.ball_subset_ball hPolynomial, Metric.ball_subset_ball hcap.le, hEssential⟩
    filter_upwards [hsClosed] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hStrict)))
  · filter_upwards [hresult.2, ae_restrict_mem measurableSet_Ioo] with t ht htm
    intro i
    refine ⟨(ht i).1, (ht i).2.trans ?_⟩
    have hH0 := (SourceExteriorNormIdentification.norms_nonneg (2 * r) ε (centers μ) V t).2.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (sq_nonneg η)) (by linarith only [hH0])

end EulerLean.Patch.EssentialSupportSourceConcentration
