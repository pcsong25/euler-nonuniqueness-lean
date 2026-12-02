import EulerLean.Patch.NeutralPairMeanDefect
import EulerLean.Patch.NeutralPairSeparation
import EulerLean.Patch.SourceSupportCost

/-!
# Genuine time-integrated mean-defect cost for a neutral pair

Source: the pair mean-frame application in Section7.2, PDF pp.80--81.
The shared kernel error DOES NOT cancel from the mean. Its contribution
is proportional to eta² T, hence at most eta^(3/2) on the source interval.
Actual centroid transport derives the mean jet and genuine defect L1
before interval integrals are compared. Current norms/masses come from
the SAME original RLF; no mean derivative or W-cost bound is an input.

The actual variance bound is an explicitly marked intermediate premise,
to be discharged by SourceNeutralPairVariance in the full stopped pair
assembly. The resulting Omega=0 budgets concern the supplied certified
coefficient paths A/B/H and the literal mean defect. Identification with
the source's literal combined exterior-norm budget is separate.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairDefectCost

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

def defect (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  PrescribedExteriorTransport.sourceDefect strengths μ V (SourceMeanCenter.center μ)
    (deriv (SourceMeanCenter.center μ)) (fun _ => 0) t

def uniformBudget (ell ellPlus Cv A₀ : ℝ) : ℝ :=
  A₀ + 2 + ellPlus + Cv * (128 / ell ^ 3 + 1 / 2)

theorem integrable_and_bound {T η R ell ellPlus Cv δ A₀ : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hη1 : η ≤ 1) (hTη : T ≤ η ^ (-1 / 2 : ℝ))
    (hR : 0 < R) (hell : 0 < ell) (hRell : R ≤ ell / 8)
    (hPlus : 0 ≤ ellPlus) (hCv : 0 ≤ Cv) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA₀ : 0 ≤ A₀)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y V : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (hvar : ∀ t ∈ Icc (0 : ℝ) T, variance (μ 0 t) + variance (μ 1 t) ≤ Cv * η ^ 2)
    {S : Set (ℝ × Plane)} (hS : IsOpen S)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x,
      x ∈ Metric.closedBall (centroid (μ i) t) (2 * R) → (t, x) ∈ S)
    (A B H : ℝ → ℝ)
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t) (hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R →
      ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t)
    (hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ) :
    let C₀ := uniformBudget ell ellPlus Cv A₀
    Integrable (defect μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∫ t in 0..T, defect μ V t) ≤ ellPlus * δ +
        Cv * ((128 / ell ^ 3) * η ^ (3 / 2 : ℝ) + η ^ 2 * δ / 2) ∧
      (∫ t in 0..T, defect μ V t) ≤ ellPlus + Cv * (128 / ell ^ 3 + 1 / 2) ∧
      Integrable (RotationCost.budget A B H (defect μ V) (fun _ => 0))
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, A t + |(0 : ℝ)| ≤ C₀) ∧
      (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ ∧
      A₀ + (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ ∧
      sSup (A '' Icc (0 : ℝ) T) +
        (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ ∧
      Integrable (fun t => SourceSupportCost.cost η strengths μ V A B H (fun _ => 0) t + H t)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∫ t in 0..T, SourceSupportCost.cost η strengths μ V A B H (fun _ => 0) t + H t) ≤
        (1 + C₀) ^ 2 + C₀ := by
  let C₀ := uniformBudget ell ellPlus Cv A₀
  let K := 128 / ell ^ 3
  let M (t : ℝ) := ellPlus * A t + Cv * η ^ 2 * (K + H t / 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, uniformBudget]; positivity
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have hb (i : Fin 2) : AbsolutelyContinuousOnInterval (centers μ i) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed).2.1
  have hsep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 2) (hne : j ≠ i) :
      ell ≤ ‖centers μ i t - centers μ j t‖ := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact (hsep t ht).1
    · rw [norm_sub_rev]; exact (hsep t ht).1
    · exact (hne rfl).elim
  have hgraph (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) : (t, centers μ i t) ∈ S :=
    hTube t ht i _ (Metric.mem_closedBall_self (by positivity))
  have hΩ : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  have hWi : Integrable (defect μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    SourceMeanCenter.integrable_sourceDefect strengths hT hell hb hsep' hΩ hS hV hgraph
  have hmean := (NeutralPairMeanDefect.transported_mean_derivative hT hflow htransport
    h1 hTop hpos hmass hc hμ hu hU hspeed hfield).2
  have hVslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * R) : ContDiffAt ℝ 2 (V t) x := by
    have hxS := hTube t ht i x (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.le)
    exact ((hV.contDiffAt (hS.mem_nhds hxS)).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :
      ‖PrescribedExteriorTransport.sourcePointVelocity strengths (centers μ) V t i -
        NeutralPairMeanDefect.meanRate μ V t‖ ≤ M t := by
    have hh := NeutralPairMeanDefect.norm_relative_le_variance_at hR hell (hsep t ht).1
      (hRell.trans (by linarith only [(hsep t ht).1]))
      (fun i => (hp t ht i).1) (fun i => (hp t ht i).2.1) (fun i => (hp t ht i).2.2.1)
      (fun i => (hp t ht i).2.2.2) (hs t ht) (hVslice t ht) (hDH t ht) (hcross t ht) i
    have h1' := mul_le_mul_of_nonneg_left (hsep t ht).2 (div_nonneg (hA0 t ht) (by norm_num : (0 : ℝ) ≤ 2))
    have h2' := mul_le_mul_of_nonneg_left (hvar t ht)
      (add_nonneg hK (div_nonneg (hH0 t ht) (by norm_num : (0 : ℝ) ≤ 2)))
    calc
      _ ≤ (A t / 2) * ‖separation μ t‖ + (K + H t / 2) *
          (variance (μ 0 t) + variance (μ 1 t)) := hh
      _ ≤ (A t / 2) * (2 * ellPlus) + (K + H t / 2) * (Cv * η ^ 2) := add_le_add h1' h2'
      _ = M t := by dsimp only [M]; ring
  have hwb : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), defect μ V t ≤ M t := by
    have hh : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), defect μ V t ≤ M t := by
      filter_upwards [hmean, ae_restrict_mem measurableSet_Ioo] with t hm htm
      have ht := Ioo_subset_Icc_self htm
      have ha := hA0 t ht
      have hh := hH0 t ht
      exact NeutralPairMeanDefect.sourceDefect_le_at (by dsimp only [M]; positivity)
        hm.2 (hpoint t ht)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hAH := NeutralPairSeparation.cost_from_budget hT.le hA hH hA0 hB0 hH0 hbudgeti hbudget
  have ha0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hA0 t ht
  have hh0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => hH0 t ht
  have hAi : Integrable A ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hAH.1.mono_nonneg hA ha0 (hh0.mono fun t ht => le_add_of_nonneg_right ht)
  have hHi : Integrable H ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    hAH.1.mono_nonneg hH hh0 (ha0.mono fun t ht => le_add_of_nonneg_left ht)
  have hAint : (∫ t in 0..T, A t) ≤ δ := by
    have hh := intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAH.1)
      (hh0.mono fun t ht => le_add_of_nonneg_right ht)
    exact hh.trans (hAH.2 T ⟨hT.le, le_rfl⟩).2
  have hHint : (∫ t in 0..T, H t) ≤ δ := by
    have hh := intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hHi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hAH.1)
      (ha0.mono fun t ht => le_add_of_nonneg_left ht)
    exact hh.trans (hAH.2 T ⟨hT.le, le_rfl⟩).2
  have hinner : Integrable (fun t => K + H t / 2) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (integrable_const K).add (hHi.div_const 2)
  have hMi : Integrable M ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (hAi.const_mul ellPlus).add (hinner.const_mul (Cv * η ^ 2))
  have hMiEq : (∫ t in 0..T, M t) = ellPlus * (∫ t in 0..T, A t) +
      Cv * η ^ 2 * (K * T + (∫ t in 0..T, H t) / 2) := by
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hAi.const_mul ellPlus))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hinner.const_mul (Cv * η ^ 2)))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hHi.div_const 2)),
      intervalIntegral.integral_div (2 : ℝ) H]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hWtime : (∫ t in 0..T, defect μ V t) ≤ ellPlus * δ + Cv * η ^ 2 * (K * T + δ / 2) := by
    have hh := intervalIntegral.integral_mono_ae_restrict hT.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hWi)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hMi) hwb
    rw [hMiEq] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hAint hPlus)
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_right hHint (by norm_num : (0 : ℝ) ≤ 2))) (by positivity)))
  have hWsharp : (∫ t in 0..T, defect μ V t) ≤ ellPlus * δ +
      Cv * (K * η ^ (3 / 2 : ℝ) + η ^ 2 * δ / 2) := by
    have hh := mul_le_mul_of_nonneg_left (IntegratedAdaptedTimeCost.squared_time_le hη hTη) (mul_nonneg hCv hK)
    nlinarith only [hWtime, hh]
  have hWuniform : (∫ t in 0..T, defect μ V t) ≤ ellPlus + Cv * (K + 1 / 2) := by
    have hp := Real.rpow_le_one hη.le hη1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hs : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
    have hd : η ^ 2 * δ ≤ 1 := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hs hδ).trans (by simpa only [one_mul] using hδ1)
    have he := mul_le_mul_of_nonneg_left hδ1 hPlus
    have hk := mul_le_mul_of_nonneg_left hp (mul_nonneg hCv hK)
    have hc' := mul_le_mul_of_nonneg_left hd (show 0 ≤ Cv / 2 by positivity)
    nlinarith only [hWsharp, he, hk, hc']
  have heq (t : ℝ) : RotationCost.budget A B H (defect μ V) (fun _ => 0) t =
      NeutralPairVarianceConcentration.budget A B H t + defect μ V t := by
    simp [RotationCost.budget, NeutralPairVarianceConcentration.budget, deriv_const, add_assoc]
  have hRotI : Integrable (RotationCost.budget A B H (defect μ V) (fun _ => 0))
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (hbudgeti.add hWi).congr (Eventually.of_forall fun t => (heq t).symm)
  have hRotSum : A₀ + (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ := by
    simp_rw [heq]
    rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hbudgeti)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hWi)]
    dsimp only [C₀, uniformBudget]
    dsimp only [K] at hWuniform
    linarith only [hbudget, hδ1, hWuniform]
  have hRot : (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ :=
    (le_add_of_nonneg_left hA₀).trans hRotSum
  have hImageNonempty : (A '' Icc (0 : ℝ) T).Nonempty :=
    ⟨A 0, mem_image_of_mem A ⟨le_rfl, hT.le⟩⟩
  have hAbound : A₀ ∈ upperBounds (A '' Icc (0 : ℝ) T) := by
    rintro a ⟨t, ht, rfl⟩
    exact hsup t ht
  have hTotal : sSup (A '' Icc (0 : ℝ) T) +
      (∫ t in 0..T, RotationCost.budget A B H (defect μ V) (fun _ => 0) t) ≤ C₀ :=
    (add_le_add (csSup_le hImageNonempty hAbound) le_rfl).trans hRotSum
  have hsupC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : A t + |(0 : ℝ)| ≤ C₀ := by
    dsimp only [C₀, uniformBudget]
    have hc' : 0 ≤ ellPlus + Cv * (128 / ell ^ 3 + 1 / 2) := by positivity
    simpa only [abs_zero, add_zero] using (hsup t ht).trans (by linarith only [hc'])
  have hCost := SourceSupportCost.integrable_and_bound hT hη hη1 hTη hell hC₀ strengths
    hflow htransport (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hu hU hspeed
    hsep' hΩ hS hV hgraph A B H hA hB hH hA0 hB0 hH0 hsupC hRotI hRot
  exact ⟨hWi, hWsharp, hWuniform, hRotI, hsupC, hRot, hRotSum, hTotal, hCost.2.2.2.1, hCost.2.2.2.2⟩

end EulerLean.Patch.NeutralPairDefectCost
