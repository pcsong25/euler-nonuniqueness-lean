import EulerLean.Patch.ShortTimeTransportCarrier
import EulerLean.Patch.NeutralPairCentroidDynamics

/-!
# A genuine short interval of strict pair geometry

Local speed on fixed balls about the actual INITIAL centroids is enough.
A positive interval is chosen after that qualitative bound. Actual
transport supplies first moments, centroid motion and centered carriers;
the two centroid motions preserve any strict initial separation margins.
No future support/separation, global original speed, center continuity,
point-vortex evolution or supplied first-exit interval is assumed.

The local bound itself is constructed from the source exterior field in
LocalExteriorFieldBounds and ShiftedLocalExteriorFieldBounds. This lemma
also applies to the actual restarted flow, with the same target margins.
-/

noncomputable section
namespace EulerLean.Patch.ShortTimePairGeometry

open Set Filter MeasureTheory Euler ClusterCorrectedTransport NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_of_local_speed {T σ ρ R r U lower upper : ℝ}
    (hσ : 0 < σ) (hσT : σ ≤ T) (hρ : 0 ≤ ρ ∧ ρ < R) (hRr : R < r) (hU : 0 ≤ U)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ}
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (hsupport : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (∫ y : Plane, μ₀ i y • y) ρ → μ₀ i x = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) σ, ∀ i x,
      x ∈ Metric.closedBall (∫ y : Plane, μ₀ i y • y) r → ‖u t x‖ ≤ U)
    (hsep : lower < ‖(∫ y : Plane, μ₀ 0 y • y) - ∫ y : Plane, μ₀ 1 y • y‖ ∧
      ‖(∫ y : Plane, μ₀ 0 y • y) - ∫ y : Plane, μ₀ 1 y • y‖ < upper) :
    ∃ τ > 0, τ ≤ σ ∧ τ ≤ T ∧
      ∀ t ∈ Icc (0 : ℝ) τ,
        (∀ i, Integrable (fun x : Plane => μ i t x • x) volume ∧
          (∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)) ∧
        lower < ‖separation μ t‖ ∧ ‖separation μ t‖ < upper := by
  let c (i : Fin 2) : Plane := ∫ y : Plane, μ₀ i y • y
  let d₀ := c 0 - c 1
  let γ := min (‖d₀‖ - lower) (upper - ‖d₀‖)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hsep.1) (sub_pos.mpr hsep.2)
  have hden : 0 < 4 * (U + 1) := by positivity
  let a := (R - ρ) / (4 * (U + 1))
  let b := γ / (4 * (U + 1))
  let τ := min σ (min a b)
  have ha : 0 < a := div_pos (sub_pos.mpr hρ.2) hden
  have hb : 0 < b := div_pos hγ hden
  have hτ : 0 < τ := lt_min hσ (lt_min ha hb)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hτa : τ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hτb : τ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hRbound : ρ + 2 * U * τ < R := by
    have hh := (le_div_iff₀ hden).mp hτa
    nlinarith only [hh, hτ.le, hρ.2]
  have hgap : 2 * U * τ < γ := by
    have hh := (le_div_iff₀ hden).mp hτb
    nlinarith only [hh, hτ.le, hγ]
  have hsmall : ρ + U * τ < r := by
    have huτ : 0 ≤ U * τ := mul_nonneg hU hτ.le
    linarith only [hRbound, hRr, huτ]
  have hp (i : Fin 2) := ShortTimeTransportCarrier.carrier_and_centroid hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ⟨hτ.le, hτσ.trans hσT⟩
    ⟨hρ.1, hρ.2.trans hRr⟩ hU (hsupport i)
    (fun t ht x hx => hspeed t ⟨ht.1, ht.2.trans hτσ⟩ i x hx) hsmall
  refine ⟨τ, hτ, hτσ, hτσ.trans hσT, ?_⟩
  intro t ht
  have hRadius : ρ + 2 * U * t < R := by
    have hh := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hU)
    linarith only [hh, hRbound]
  have hd : ‖separation μ t - d₀‖ ≤ 2 * U * t := by
    have h0 : ‖centers μ 0 t - c 0‖ ≤ U * t := (hp 0 t ht).2.1
    have h1' : ‖centers μ 1 t - c 1‖ ≤ U * t := (hp 1 t ht).2.1
    have heq : separation μ t - d₀ = (centers μ 0 t - c 0) - (centers μ 1 t - c 1) := by
      dsimp only [separation, d₀, centers, CorrectedEnergyStatic.center, TransportMoment.centroid]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith only [h0, h1'])
  have hdγ : ‖separation μ t - d₀‖ < γ :=
    hd.trans_lt ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * U)).trans_lt hgap)
  have hlo : ‖d₀‖ - ‖separation μ t‖ ≤ ‖separation μ t - d₀‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le d₀ (separation μ t)
  have hhi := norm_sub_norm_le (separation μ t) d₀
  have hγlo : γ ≤ ‖d₀‖ - lower := min_le_left _ _
  have hγhi : γ ≤ upper - ‖d₀‖ := min_le_right _ _
  refine ⟨?_, by linarith only [hlo, hdγ, hγlo], by linarith only [hhi, hdγ, hγhi]⟩
  intro i
  refine ⟨(hp i t ht).1, ?_⟩
  filter_upwards [(hp i t ht).2.2.2] with x hx
  exact fun hout => hx (fun hin => hout (Metric.closedBall_subset_closedBall hRadius.le hin))

end EulerLean.Patch.ShortTimePairGeometry
