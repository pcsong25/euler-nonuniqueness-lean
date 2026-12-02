import EulerLean.Patch.LocalizedStoppedNeutralPairConcentration
import EulerLean.Patch.NeutralPairStopGeometry
import EulerLean.Foundation.ContinuousSupportStop
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Neutral-pair concentration with the literal strict-past budget condition

Only weak separation and the closed own-centroid carrier are assumed on
this prefix. Actual transport gives centroid continuity without an
original speed or center-AC assumption. A genuine first separation
contact supplies a STRICT past, so the caller's numerical budget applies
on that SAME restricted original interval. The actual localized PDE
estimate gives a quarter-gap improvement and contradicts contact.

Consequently separation is strict throughout the prefix, and the
numerical condition applies at its endpoint. The same localized theorem
then gives all conclusions with UNCHANGED constants. No first-hit,
strict-separation, global numeric budget or temporal L1 certificate is
postulated. Positive time and the honest stopped geometry remain explicit.
-/

noncomputable section
namespace EulerLean.Patch.GoodPrefixNeutralPairConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 32) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 < T)
        (_hpre : 0 ≤ spre) (_htime : spre + T ≤ η ^ (-1 / 2 : ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24 : ∀ i, (∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) ≤
      Cinit * (η * (1 + spre)) ^ 8)
    (_hinitSupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y)
        (Cinit * SupportScale.polynomialRadius η spre) → μ₀ i x = 0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hcheck : ∀ τ ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Ico (0 : ℝ) τ, ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) →
        (∀ t ∈ Icc (0 : ℝ) τ, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀) ∧
        (∫ t in 0..τ, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) ∧
          variance (μ i t) + deficit η (μ i t) ≤ C * η ^ 2 ∧
          Integrable (fun x : Plane => μ i t x * ‖x - centers μ i t‖ ^ 24) volume ∧
          0 ≤ (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ∧
          (∫ x : Plane, μ i t x * ‖x - centers μ i t‖ ^ 24) ≤ C * (η * (1 + spre + t)) ^ 8 ∧
          (∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) → μ i t x = 0) ∧
          SourceEssentialSupport.essentialSupport (μ i t) ⊆
            Metric.ball (centers μ i t) (C * SupportScale.polynomialRadius η (spre + t)) ∧
          C * SupportScale.polynomialRadius η (spre + t) < R / 2 ∧
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) (R / 2) → μ i t x = 0)) ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i,
        HasDerivAt (centers μ i) (centroidRate (μ i) u t) t ∧
        ‖deriv (centers μ i) t - PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i‖ ≤
          C * η ^ 2 * (1 + NeutralPairSourceNorms.hessianNorm r (centers μ) V t)) := by
  obtain ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R,
      C, hC, hQuarter, hMain⟩ :=
    LocalizedStoppedNeutralPairConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, hδ01, η₀, hη₀, hη01, hη0R, C, hC, hQuarter, ?_⟩
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hs hsep hinitSep
    V hfield S hS hV hdiv hTube hcheck
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  have hb (i : Fin 2) : ContinuousOn (centers μ i) (Icc (0 : ℝ) T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact TransportedCentroidContinuity.continuous_centroid hR.le hflow (htransport i)
      (h1 i) (hTop i) (hmass i) (fun t ht => hs t ht i)
  have hd : ContinuousOn (separation μ) (Icc (0 : ℝ) T) := (hb 0).sub (hb 1)
  have hg : ContinuousOn (fun t => NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ t))
      (Icc (0 : ℝ) T) :=
    (NeutralPairStopGeometry.continuous_monitor ellMinus ellPlus).comp_continuousOn hd
  have h0 : NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ 0) < 1 :=
    (NeutralPairStopGeometry.nonpos_of_initial hMinus hPlus hinitSep).trans_lt (by norm_num)
  have hstrict : ∀ t ∈ Icc (0 : ℝ) T,
      ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus := by
    intro t ht
    by_contra hn
    have hbad : 1 ≤ NeutralPairStopGeometry.monitor ellMinus ellPlus (separation μ t) := by
      apply le_of_not_gt
      intro hlt
      exact hn ((NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp hlt)
    obtain ⟨σ, hσ, hcontact, hpast⟩ := ContinuousSupportStop.exists_first_contact
      hT.le hg h0 ⟨t, ht, hbad⟩
    have hσcc : σ ∈ Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2⟩
    have hpastSep : ∀ q ∈ Ico (0 : ℝ) σ,
        ellMinus / 2 < ‖separation μ q‖ ∧ ‖separation μ q‖ < 2 * ellPlus :=
      fun q hq => (NeutralPairStopGeometry.lt_one_iff hMinus hPlus _).mp (hpast q hq)
    obtain ⟨hsupσ, hbudgetσ⟩ := hcheck σ hσcc hpastSep
    have hsub : Icc (0 : ℝ) σ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hσ.2
    have hσtime : spre + σ ≤ η ^ (-1 / 2 : ℝ) := by linarith only [htime, hσ.2]
    have hPrefix := hMain hη hηη hδ hδδ hσ.1 hpre hσtime μ μ₀
      (hflow.restrict hσ.1.le hσ.2) (fun i => (htransport i).restrict hσ.2)
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport
      (fun i => IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ i) hσ.2)
      (fun q hq => hs q (hsub hq)) (fun q hq => hsep q (hsub hq)) hinitSep
      V (fun q hq => hfield q (hsub hq)) hS hV hdiv (fun q hq => hTube q (hsub hq))
      hsupσ hbudgetσ
    have hEnd := (hPrefix.1 σ ⟨hσ.1.le, le_rfl⟩).2
    have hgap : ‖separation μ σ - separation μ 0‖ ≤ ellMinus / 4 := hEnd.1.trans hEnd.2.1
    have hhalf := NeutralPairStopGeometry.le_half_of_quarter_gap hMinus hOrder hinitSep hgap
    rw [hcontact] at hhalf
    norm_num at hhalf
  obtain ⟨hsup, hbudget⟩ := hcheck T ⟨hT.le, le_rfl⟩
    (fun q hq => hstrict q ⟨hq.1, hq.2.le⟩)
  exact hMain hη hηη hδ hδδ hT hpre htime μ μ₀ hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hs hsep hinitSep
    V hfield hS hV hdiv hTube hsup hbudget

end EulerLean.Patch.GoodPrefixNeutralPairConcentration
