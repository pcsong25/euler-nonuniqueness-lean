import EulerLean.Patch.UnstoppedNeutralPairFullConcentration

/-!
# Actual neutral-pair concentration on every nonnegative interval

Source: Lemma3.3, PDF page25, including the allowed zero-length case.
One enlarged constant and smaller core/budget thresholds precede ALL
physical data and the caller's arbitrary positive delta. Positive time
uses the proved simultaneous stop removal. At time zero, the ORIGINAL
RLF initial identity and exact transport give the actual initial density
class; genuine weighted integrability and rearrangement establish moment
and deficit signs before the legitimate initial estimates transfer.
Strict open essential support follows from the strict enlargement of the
initial carrier, and the actual half-radius carrier is retained.

No endpoint derivative is asserted on the empty open interval. The
initial Lp/height/mass/compact certificates and qualitative global field
scope remain explicit; no broad abstract or named Lemma3.3 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.NonnegativeNeutralPairFullConcentration

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics SourceEssentialSupport
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 32) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T spre : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 ≤ T)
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
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2 * U * T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
      ‖u t x - u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x - y‖)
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
  obtain ⟨R, hR, hRr, hRl, δp, hδp, hδp1, ηp, hηp, hηp1, hηpR, Cp, hCp, _, hPositive⟩ :=
    UnstoppedNeutralPairFullConcentration.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  let C := 1 + Cp + Cinit
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCinit]
  have hCpC : Cp ≤ C := by dsimp only [C]; linarith only [hCinit]
  have hCiC : Cinit < C := by dsimp only [C]; linarith only [hCp]
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  obtain ⟨ηs, hηs, _, hSmall⟩ := SupportScale.exists_threshold (zero_le_one.trans hC1) (half_pos hR)
  let η₀ := min ηp ηs
  have hη₀ : 0 < η₀ := lt_min hηp hηs
  have hη01 : η₀ < 1 := (min_le_left _ _).trans_lt hηp1
  have hη0R : η₀ < R := (min_le_left _ _).trans_lt hηpR
  let δs := (ellMinus / 4) / (C * (ellPlus + 1))
  have hden : 0 < C * (ellPlus + 1) := mul_pos (zero_lt_one.trans_le hC1) (by linarith only [hPlus])
  have hδs : 0 < δs := div_pos (by positivity) hden
  let δ₀ := min δp δs
  have hδ₀ : 0 < δ₀ := lt_min hδp hδs
  have hsmallδ : C * (ellPlus + 1) * δ₀ ≤ ellMinus / 4 := by
    calc
      _ ≤ C * (ellPlus + 1) * δs := mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = ellMinus / 4 := mul_div_cancel₀ _ hden.ne'
  have hη0sq : η₀ ^ 2 ≤ 1 := by nlinarith only [hη₀.le, hη01.le]
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, (min_le_left _ _).trans hδp1,
    η₀, hη₀, hη01, hη0R, C, hC1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hη0sq]) (zero_le_one.trans hC1)) hδ₀.le).trans hsmallδ
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo
    hRange hspeed hmod hinitSep V hfield S hS hV hdiv hTube hcheck
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηs' : η < ηs := hηη.trans_le (min_le_right _ _)
  have hδp' : δ ≤ δp := hδδ.trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hpoly (t : ℝ) (ht : 0 ≤ t) : 0 < SupportScale.polynomialRadius η (spre + t) := by
    unfold SupportScale.polynomialRadius
    exact mul_pos (Real.rpow_pos_of_pos hη _)
      (Real.rpow_pos_of_pos (by linarith only [hpre, ht]) _)
  have hpolysmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) < R / 2 :=
    hSmall η hη hηs' (spre + t) (by linarith only [hpre, ht.1]) (by linarith only [htime, ht.2])
  have hcap : C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 := by
    have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hηsq]) (zero_le_one.trans hC1)) hδ.le).trans
        ((mul_le_mul_of_nonneg_left hδδ hden.le).trans hsmallδ)
  by_cases hTp : 0 < T
  · have hp := hPositive hη hηp' hδ hδp' hTp hpre htime μ μ₀ hflow htransport
      h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
      hinitSep V hfield hS hV hdiv hTube hcheck
    constructor
    · intro t ht
      constructor
      · intro i
        have hh := (hp.1 t ht).1 i
        have hRadius : Cp * SupportScale.polynomialRadius η (spre + t) ≤
            C * SupportScale.polynomialRadius η (spre + t) :=
          mul_le_mul_of_nonneg_right hCpC (hpoly t ht.1).le
        refine ⟨hh.1, hh.2.1, hh.2.2.1.trans (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η)),
          hh.2.2.2.1, hh.2.2.2.2.1,
          hh.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCpC (by positivity)), ?_,
          (hh.2.2.2.2.2.2.2.1).trans (Metric.ball_subset_ball hRadius), hpolysmall t ht,
          hh.2.2.2.2.2.2.2.2.2⟩
        filter_upwards [hh.2.2.2.2.2.2.1] with x hx
        exact fun hn => hx (fun hin => hn (Metric.ball_subset_ball hRadius hin))
      · obtain ⟨hg, _, hlo, hhi⟩ := (hp.1 t ht).2
        exact ⟨hg.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpC (by positivity)) hδ.le), hcap, hlo, hhi⟩
    · filter_upwards [hp.2, ae_restrict_mem measurableSet_Ioo] with t hdt ht
      intro i
      refine ⟨(hdt i).1, (hdt i).2.trans ?_⟩
      have hH0 := (NeutralPairSourceNorms.norms_nonneg r (centers μ) V t).2.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpC (sq_nonneg η)) (by linarith only [hH0])
  · have hTzero : T = 0 := le_antisymm (le_of_not_gt hTp) hT
    subst T
    have hzero (i : Fin 2) : μ i 0 =ᵐ[volume] μ₀ i := by
      filter_upwards [hflow.trajectories, htransport i 0 ⟨le_rfl, le_rfl⟩] with x hx hh
      simpa only [hx.2.1] using hh
    have hcenter (i : Fin 2) : centers μ i 0 = ∫ y : Plane, μ₀ i y • y :=
      IntervalCentroidTransport.centroid_initial (le_refl (0 : ℝ)) hflow (htransport i)
    constructor
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      constructor
      · intro i
        have hcurrentPos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i 0 x := by
          filter_upwards [hzero i, hpos i] with x hx hp
          rwa [hx]
        have hSM : AEStronglyMeasurable (μ i 0) volume := (h1 i).aestronglyMeasurable.congr (hzero i).symm
        have hID := VarianceConcentration.variance_deficit_congr (hzero i) η
        have hI0 : 0 ≤ variance (μ i 0) :=
          integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (sq_nonneg _))
        have hsBall : ∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.ball (∫ y : Plane, μ₀ i y • y)
              (Cinit * SupportScale.polynomialRadius η spre + 1) → μ₀ i x = 0 := by
          filter_upwards [hinitSupport i] with x hx
          exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp hin).trans_lt (lt_add_one _))))
        have hDinitial : 0 ≤ deficit η (μ₀ i) := BallRearrangement.deficit_nonneg hη
          (h1 i) (hpos i) (hheight i) (hmass i) (LogarithmicTaylor.ae_support_origin hsBall)
        have hD0 : 0 ≤ deficit η (μ i 0) := by rw [hID.2]; exact hDinitial
        have hIDbound : variance (μ i 0) + deficit η (μ i 0) ≤ C * η ^ 2 := by
          rw [hID.1, hID.2]
          exact (hinit i).trans (mul_le_mul_of_nonneg_right hCiC.le (sq_nonneg η))
        have hi24 : Integrable
            (fun x : Plane => μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) volume :=
          CenteredDensityEstimate.integrable_weighted (hTop i) (hinitSupport i)
            (((continuous_id.sub continuous_const).norm.pow 24).continuousOn)
        have h24eq : (fun x : Plane => μ i 0 x * ‖x - centers μ i 0‖ ^ 24) =ᵐ[volume]
            (fun x => μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24) :=
          (hzero i).mono fun x hx => by dsimp only; rw [hx, hcenter i]
        have h24 : (∫ x : Plane, μ i 0 x * ‖x - centers μ i 0‖ ^ 24) =
            ∫ x : Plane, μ₀ i x * ‖x - (∫ y : Plane, μ₀ i y • y)‖ ^ 24 := integral_congr_ae h24eq
        have h24bound : (∫ x : Plane, μ i 0 x * ‖x - centers μ i 0‖ ^ 24) ≤ C * (η * (1 + spre + 0)) ^ 8 := by
          rw [h24]
          simpa only [add_zero] using (hinit24 i).trans (mul_le_mul_of_nonneg_right hCiC.le (by positivity))
        have hsClosed : ∀ᵐ x ∂(volume : Measure Plane),
            x ∉ Metric.closedBall (centers μ i 0) (Cinit * SupportScale.polynomialRadius η spre) → μ i 0 x = 0 := by
          rw [hcenter i]
          filter_upwards [hzero i, hinitSupport i] with x hx hs
          exact fun hn => hx.trans (hs hn)
        have hstrict : Cinit * SupportScale.polynomialRadius η spre < C * SupportScale.polynomialRadius η (spre + 0) :=
          by simpa only [add_zero] using mul_lt_mul_of_pos_right hCiC (by simpa only [add_zero] using hpoly 0 le_rfl)
        have hEss := SourceEssentialSupport.support_subset_closed hSM Metric.isClosed_closedBall hsClosed
        refine ⟨hI0, hD0, hIDbound, hi24.congr h24eq.symm,
          integral_nonneg_of_ae (hcurrentPos.mono fun x hx => mul_nonneg hx (by positivity)), h24bound,
          ?_, ?_, hpolysmall 0 ⟨le_rfl, le_rfl⟩, ?_⟩
        · filter_upwards [hsClosed] with x hx
          exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hstrict)))
        · intro x hx
          exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hEss hx)).trans_lt hstrict)
        · filter_upwards [hsClosed] with x hx
          exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall
            (hstrict.le.trans (hpolysmall 0 ⟨le_rfl, le_rfl⟩).le) hin))
      · refine ⟨?_, hcap, ?_, ?_⟩
        · simp only [sub_self, norm_zero]
          positivity
        · linarith only [hinitSep.1, hMinus]
        · linarith only [hinitSep.2, hPlus]
    · simp

end EulerLean.Patch.NonnegativeNeutralPairFullConcentration
