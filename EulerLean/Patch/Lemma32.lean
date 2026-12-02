import EulerLean.Patch.RearrangedLocalizedSourceConcentration
import EulerLean.Patch.ClusterImpulse
import EulerLean.Euler.PlanarConvection

/-!
# Lemma 3.2: concentration with the quantified rotation cost

Source: arXiv:2610.40553v1, PDF page24, proof on pages75--80. The source
cardinality, signs and their zero sum are fixed BEFORE the quantitative
constants. The literal velocity is the finite signed sum of the component
canonical fields plus the exterior. Genuine current L1/L-infinity data
and kernel-row integrability prove its equality with the cluster field.

Initial rearrangements and TRUE open essential support supply every
initial analytic certificate internally. The original rough regular
flow, current densities, physical velocity and exterior are retained.
The rotation is only AC. Its budget uses a genuine extended supremum
and nonnegative Lebesgue integral, retaining H squared, |Omega'| and the
actual mean-frame defect. No hidden temporal L1 hypothesis is supplied.

The functions are ordinary jointly AE measurable density representatives;
the displayed physical velocity decomposition is pointwise. The exterior
is genuinely jointly smooth on the provided open neighborhood of the
closed moving tubes, with actual zero divergence and physical curl.
No invariance under arbitrary nonjoint spacetime null modifications is
claimed. The stronger core does not need the upper mean-radius or curl
hypothesis, but both source hypotheses are present here.
-/

noncomputable section
namespace EulerLean.Patch

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open scoped ENNReal Topology

theorem lemma_3_2 (m : ℕ) (_hm : m ∈ ({2, 4} : Set ℕ)) (ε : Fin m → ℝ)
    (hε : ∀ i, ε i ∈ ({-1, 1} : Set ℝ)) (hεsum : ∑ i, ε i = 0)
    {r ellMinus ellPlus C0 Cinit : ℝ}
    (hr : 0 < r) (hMinus : 0 < ellMinus) (_hOrder : ellMinus ≤ ellPlus)
    (hrl : r ≤ ellMinus / 16) (hC0 : 1 ≤ C0) (hCinit : 1 ≤ Cinit) :
    ∃ C ≥ 1, ∃ η₀ > 0, η₀ < 1 ∧
      ∀ {η T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 ≤ T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
        (μ : Fin m → ℝ → Plane → ℝ) (μ₀ : Fin m → Plane → ℝ)
        {u X Y : ℝ → Plane → Plane}
        (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
        (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
        (_hμ₀ : ∀ i, AEMeasurable (μ₀ i) volume)
        (_hrearrangement : ∀ i,
          Measure.map (μ₀ i) volume = Measure.map (DiskDensity.density η) volume)
        (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
        (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
          Cinit * (η * (1 + spre)) ^ 8)
        (_hinitSupport : ∀ i, SourceEssentialSupport.essentialSupport (μ₀ i) ⊆
          Metric.ball (∫ y : Plane, μ₀ i y • y) (Cinit * SupportScale.polynomialRadius η spre))
        (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
        (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i →
          ellMinus ≤ ‖centers μ i t - centers μ j t‖)
        (_hMean : ∀ t ∈ Icc (0 : ℝ) T, ∀ i,
          ‖centers μ i t - SourceMeanCenter.center μ t‖ ≤ ellPlus)
        (V : ℝ → Plane → Plane)
        (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
          u t x = (∑ j, ε j • canonicalVelocity (μ j t) x) + V t x)
        {S : Set (ℝ × Plane)} (_hS : IsOpen S)
        (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
        (_hdiv : ∀ p ∈ S,
          LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
        (_hcurl : ∀ p ∈ S, PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2) = 0)
        (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
          x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
        {Ω : ℝ → ℝ} (_hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
        (_hbudget : ExtendedSourceRotationBudget.total T r ε μ V Ω ≤ ENNReal.ofReal C0),
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
          0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
          variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
          SourceEssentialSupport.essentialSupport (μ i t) ⊆
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
          Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ⊆
            Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ∧
          Metric.ball (centers μ i t) (C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ)) ⊆
            Metric.ball (centers μ i t) r ∧
          C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r) ∧
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
          HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
          ‖deriv (centers μ i) t -
            ((∑ j ∈ Finset.univ.erase i, ε j • kernel (centers μ i t - centers μ j t)) +
              V t (centers μ i t))‖ ≤
            C * η ^ 2 * (1 + SourceExteriorNormIdentification.hessianNorm (2 * r) (centers μ) V t)) := by
  have hε2 (i : Fin m) : ε i ^ 2 = 1 := by
    have hi := hε i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi | hi <;> rw [hi] <;> norm_num
  obtain ⟨R, hR, _, hRr, η₀, hη₀, hη01, C, hC, hMain⟩ :=
    RearrangedLocalizedSourceConcentration.exists_constants (ι := Fin m) hr hMinus hrl
      (zero_le_one.trans hC0) (zero_le_one.trans hCinit)
  refine ⟨C, hC, η₀, hη₀, hη01, ?_⟩
  intro η T spre hη hηη hT hpre htime μ μ₀ u X Y hflow htransport
    hμ₀ hrearrangement hinit hinit24 hinitSupport hμ hsep _hMean V hfield
    S hS hV hdiv _hcurl hTube Ω hΩ hbudget
  have hInitial (i : Fin m) :=
    SourceInitialRearrangement.initial_properties hη (hμ₀ i) (hrearrangement i)
  have hclosed (i : Fin m) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0 := by
    filter_upwards [SourceEssentialSupport.ae_zero_outside ((hInitial i).1 1).aestronglyMeasurable
      (hInitial i).2.1] with x hx
    intro hout
    apply hx
    exact fun hin => hout (Metric.ball_subset_closedBall (hinitSupport i hin))
  have hCurrent1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin m) : MemLp (μ i t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i)
      ((hInitial i).1 1) t ht).1
  have hCurrentTop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin m) : MemLp (μ i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i)
      ((hInitial i).1 ⊤) t ht).1
  have hCanonicalSum (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x =
        ∑ j, ε j • canonicalVelocity (μ j t) x :=
    ClusterImpulse.canonical_vorticity ε (fun j => μ j t) (hCurrent1 t ht) (hCurrentTop t ht) x
  have hField (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity ε μ t) x + V t x := by
    rw [hCanonicalSum t ht x]
    exact hfield t ht x
  have hp := hMain hη hηη hT hpre htime ε μ μ₀ hε2 hεsum hflow htransport
    hμ₀ hrearrangement hinit hinit24 hclosed hμ hsep V hField hS hV hdiv hTube hΩ hbudget
  constructor
  · intro t ht i
    obtain ⟨hI, hD, hID, hi24, hM0, hM24, _, hPoly, hSmall, hEss, _, _⟩ := hp.1 t ht i
    have hRadius : C * (2 : ℝ) ^ (2 / 5 : ℝ) * η ^ (1 / 45 : ℝ) < r :=
      hSmall.trans ((half_lt_self hR).trans (hRr.trans (half_lt_self hr)))
    exact ⟨hI, hD, hID, hi24, hM0, hM24, hEss,
      Metric.ball_subset_ball hPoly, Metric.ball_subset_ball hRadius.le, hRadius⟩
  · filter_upwards [hp.2] with t ht
    intro i
    exact ⟨(ht i).1, by simpa only [PrescribedExteriorTransport.sourcePointVelocity] using (ht i).2⟩

end EulerLean.Patch
