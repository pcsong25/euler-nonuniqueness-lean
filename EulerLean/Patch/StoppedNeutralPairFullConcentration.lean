import EulerLean.Patch.LiteralNormNeutralPairSeparation
import EulerLean.Patch.NeutralPairDefectCost
import EulerLean.Patch.SourceFullConcentration

/-!
# Full neutral-pair concentration on the same stopped interval

Source: Section7.2, PDF pp.80--81. Actual pair energy FIRST gives variance
and separation, then the true mean-frame defect gives the Omega=0 cost.
Only after those derived certificates are available is the proved physical
moment24/support argument applied. There is no circular variance/defect
budget assumption. One radius, budget threshold, core threshold and
constant precede ALL density, interval and actual-budget data.

The CLOSED stopping carrier lies strictly inside the analytic pair radius.
Both the genuine half-radius carrier and the separation improvement hold
on the SAME provisional interval. The initial stop and positive time,
plus qualitative globally continuous bounded Osgood field certificates,
remain explicit here. Their actual common first-stop removal and the
broader abstract source-flow interpretation are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.StoppedNeutralPairFullConcentration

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
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U Ao Co : ℝ} (_hU : 0 ≤ U) (_hAo : 0 < Ao) (_hCo : 0 ≤ Co)
    (_hRange : 1 + 2 * U * T ≤ Ao)
    (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (_hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ Ao →
      ‖u t x - u t y‖ ≤ Co * Osgood.osgoodModulus Ao ‖x - y‖)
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
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀)
    (_hbudget : (∫ t in 0..T, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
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
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  obtain ⟨Rp, hRp, hRpr, hRpl, δp, hδp, hδp1, ηp, hηp, hηp1, hηpR, Cp, hCp, _, hPair⟩ :=
    LiteralNormNeutralPairSeparation.exists_constants hr hMinus hOrder (by linarith only [hrl, hMinus]) hA₀ hCinit
  let R := Rp / 2
  have hR : 0 < R := half_pos hRp
  have hRr : R < r := (half_lt_self hRp).trans hRpr
  have hRl : R ≤ ellMinus / 32 := (half_le_self hRp.le).trans hRpl
  let C₀ := NeutralPairDefectCost.uniformBudget (ellMinus / 2) ellPlus Cp A₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, NeutralPairDefectCost.uniformBudget]; positivity
  obtain ⟨ηg, hηg, hηg1, Cg, hCg, hGeneral⟩ :=
    SourceFullConcentration.exists_constants (ι := Fin 2) hr (half_pos hMinus)
      (by linarith only [hrl]) hC₀ hCinit
  let C := 1 + Cp + Cg
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCp, hCg]
  have hCpC : Cp ≤ C := by dsimp only [C]; linarith only [hCg]
  have hCgC : Cg < C := by dsimp only [C]; linarith only [hCp]
  obtain ⟨ηs, hηs, _, hSmall⟩ := SupportScale.exists_threshold (zero_le_one.trans hC) (half_pos hR)
  let η₀ := min ηp (min ηg (min ηs (R / 2)))
  have hη₀ : 0 < η₀ := lt_min hηp (lt_min hηg (lt_min hηs (half_pos hR)))
  have hη01 : η₀ < 1 := (min_le_left _ _).trans_lt hηp1
  have hη0R : η₀ < R :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hR)
  let δs := (ellMinus / 4) / (C * (ellPlus + 1))
  have hden : 0 < C * (ellPlus + 1) := mul_pos (zero_lt_one.trans_le hC) (by linarith only [hPlus])
  let δ₀ := min δp δs
  have hδs : 0 < δs := div_pos (by positivity) hden
  have hδ₀ : 0 < δ₀ := lt_min hδp hδs
  have hsmallδ : C * (ellPlus + 1) * δ₀ ≤ ellMinus / 4 := by
    calc
      _ ≤ C * (ellPlus + 1) * δs := mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = ellMinus / 4 := mul_div_cancel₀ _ hden.ne'
  have hη0sq : η₀ ^ 2 ≤ 1 := by nlinarith only [hη₀.le, hη01.le]
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, (min_le_left _ _).trans hδp1,
    η₀, hη₀, hη01, hη0R, C, hC, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hη0sq]) (zero_le_one.trans hC)) hδ₀.le).trans hsmallδ
  intro η δ T spre hη hηη hδ hδδ hT hpre htime μ μ₀ u X Y hflow htransport
    h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo
    hRange hspeed hmod hs hsep hinitSep V hfield S hS hV hdiv hTube hsup hbudget
  have hηp' : η < ηp := hηη.trans_le (min_le_left _ _)
  have hηg' : η < ηg := hηη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηs' : η < ηs :=
    hηη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη1 : η ≤ 1 := hηp'.le.trans hηp1.le
  have hδp' : δ ≤ δp := hδδ.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδp'.trans hδp1
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hsPair (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centroid (μ i) t) Rp → μ i t x = 0 := by
    filter_upwards [hs t ht i] with x hx
    exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hin).trans_lt (half_lt_self hRp))))
  have hpair := hPair hη hηp' hδ hδp' hT μ μ₀ hflow htransport
    h1 hTop hpos hheight hmass hc hinit hμ huAE hU hspeed hsPair hsep hinitSep V hfield hS hV hdiv hTube hsup hbudget
  let A := NeutralPairSourceNorms.spatialNorm r (centers μ) V
  let B := NeutralPairSourceNorms.materialNorm r (centers μ) V
  let H := NeutralPairSourceNorms.hessianNorm r (centers μ) V
  obtain ⟨_, _, _, hA, hB, hH, hBudgetI, hbounds⟩ :=
    NeutralPairSourceNorms.coefficient_certificates hr hT (half_pos hMinus) hflow htransport
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ huAE hU hspeed
      (fun t ht => (hsep t ht).1) hS hV hTube
  have hA0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ A t := (hbounds t ht).1.1
  have hB0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ B t := (hbounds t ht).1.2.1
  have hH0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ H t := (hbounds t ht).1.2.2
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : variance (μ 0 t) + variance (μ 1 t) ≤ Cp * η ^ 2 := by
    obtain ⟨_, _, _, _, _, hh, hp⟩ := hpair.2.2.2.2 t ht
    have h0 := (hp 0).2
    have h1' := (hp 1).2
    simp only [Fin.sum_univ_two] at hh
    linarith only [hh, h0, h1']
  have hfield' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x := by
    simpa only [ClusterVarianceDynamics.clusterVorticity, vorticity_eq] using hfield t ht x
  have hclosed (t : ℝ) (i : Fin 2) (x : Plane) (hx : ‖x - centroid (μ i) t‖ < 2 * r) :
      x ∈ Metric.closedBall (centers μ i t) (2 * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x - centroid (μ i) t‖ ≤ 2 * r
    exact hx.le
  have hDH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * r) : ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t :=
    ((hbounds t ht).2.2 i i x (hclosed t i x hx)).2.2
  obtain ⟨_, _, _, hRotI, hSupC, hRot, _, _, _, _⟩ :=
    NeutralPairDefectCost.integrable_and_bound hT hη hη1 (by linarith only [htime, hpre]) hRp
      (half_pos hMinus) (by linarith only [hRpl, hMinus]) hPlus.le (zero_le_one.trans hCp) hδ.le hδ1 hA₀
      hflow htransport h1 hTop hpos hmass hc hμ huAE hU hspeed hfield' hsPair hsep hvar
      hS hV (fun t ht i x hx => hTube t ht i x (Metric.closedBall_subset_closedBall (by linarith only [hRpr]) hx))
      A B H hA hB hH hA0 hB0 hH0 hsup
      (fun t ht i x hx => hDH t ht i x (by linarith only [hx, hRpr]))
      (fun t ht => (hbounds t ht).2.1) hBudgetI hbudget
  have hΩ : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have hsep' := NeutralPairSourceNorms.pair_separation (b := centers μ) (ell := ellMinus / 2)
    (fun t ht => (hsep t ht).1)
  have hFull := hGeneral hη hηg' hT hpre htime strengths μ μ₀
    (by intro i; fin_cases i <;> norm_num [strengths]) (by norm_num [Fin.sum_univ_two, strengths])
    hflow htransport h1 hTop hpos hheight hmass hc hinit hinit24 hinitSupport hμ hu hU hAo hCo hRange hspeed hmod
    hsep' V hfield hS hV hdiv hTube A B H hΩ hA hB hH hA0 hB0 hH0 hSupC
    (by
      intro t ht i x hx
      exact ((hbounds t ht).2.2 i i x (Metric.closedBall_subset_closedBall
        (by linarith only [hr]) (Metric.ball_subset_closedBall hx))).1)
    (by
      intro t ht i x hx
      rw [NeutralPairMeanDefect.pointVelocity_eq]
      change ‖x - centroid (μ i) t‖ < r at hx
      exact ((hbounds t ht).2.2 i i x (hclosed t i x (by linarith only [hx, hr]))).2.1)
    (by
      intro t ht i x hx
      change ‖x - centroid (μ i) t‖ < r at hx
      exact hDH t ht i x (by linarith only [hx, hr])) hRotI hRot
  have hpolysmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      C * SupportScale.polynomialRadius η (spre + t) < R / 2 :=
    hSmall η hη hηs' (spre + t) (by linarith only [hpre, ht.1]) (by linarith only [htime, ht.2])
  constructor
  · intro t ht
    constructor
    · intro i
      have hh := hFull.1 t ht i
      have hpoly : 0 < SupportScale.polynomialRadius η (spre + t) := by
        unfold SupportScale.polynomialRadius
        exact mul_pos (Real.rpow_pos_of_pos hη _)
          (Real.rpow_pos_of_pos (by linarith only [hpre, ht.1]) _)
      have hstrict := mul_lt_mul_of_pos_right hCgC hpoly
      have hback : μ i t =ᵐ[volume] (fun x => μ₀ i (Y t x)) :=
        ((hflow.inverse_at t ht).transport_iff (μ i t) (μ₀ i)).mp (htransport i t ht)
      have hMeas : AEStronglyMeasurable (μ i t) volume :=
        ((h1 i).aestronglyMeasurable.comp_quasiMeasurePreserving
          (hflow.inverse_at t ht).inverse_measurePreserving.quasiMeasurePreserving).congr hback.symm
      have hclosedSupport := SourceEssentialSupport.support_subset_closed hMeas
        Metric.isClosed_closedBall hh.2.2.2.2.2.2.1
      refine ⟨hh.1, hh.2.1, hh.2.2.1.trans (mul_le_mul_of_nonneg_right hCgC.le (sq_nonneg η)),
        hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1.trans
          (mul_le_mul_of_nonneg_right hCgC.le (by positivity)), ?_, ?_, hpolysmall t ht, ?_⟩
      · filter_upwards [hh.2.2.2.2.2.2.1] with x hx
        exact fun hn => hx (fun hin => hn (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt hstrict)))
      · intro x hx
        exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hclosedSupport hx)).trans_lt hstrict)
      · filter_upwards [hh.2.2.2.2.2.2.1] with x hx
        exact fun hn => hx (fun hin => hn (Metric.closedBall_subset_closedBall
          (hstrict.le.trans (hpolysmall t ht).le) hin))
    · obtain ⟨_, hgap, _, hlo, hhi, _, _⟩ := hpair.2.2.2.2 t ht
      refine ⟨hgap.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCpC (by positivity)) hδ.le), ?_, hlo, hhi⟩
      have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hηsq]) (zero_le_one.trans hC)) hδ.le).trans
          ((mul_le_mul_of_nonneg_left hδδ hden.le).trans hsmallδ)
  · filter_upwards [hFull.2, ae_restrict_mem measurableSet_Ioo] with t ht htm
    intro i
    refine ⟨(ht i).1, (ht i).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCgC.le (sq_nonneg η))
      (by linarith only [hH0 t (Ioo_subset_Icc_self htm)])

end EulerLean.Patch.StoppedNeutralPairFullConcentration
