import EulerLean.Patch.BootstrapEarlySectionRate
import EulerLean.Patch.BootstrapNormalizedSourceData

/-! The true receiver weight times the isolated rotating donor forcing
has coefficient H on the finite physical crossing interval. A single
large scale works for every phase and cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSectionForcingCoefficient
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open CurrentWeightedDifferenceIntegral ReceiverCoefficient
open private analytic_prices_small weighted_model from EulerLean.Patch.OriginalReceiverUniformAmplitude
open scoped Topology

theorem eventually_model_of_origin {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hK:16≤C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapSectionChartOrigin.AtOrigin h n → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      ∀ψ:ℝ,let S:=(ts-te)/tau q L n
        let a:=nativeRate h n te
        let f:=actualForcing (normalizedShift r) (timeRatio q L n) ψ
        IntervalIntegrable (fun s=>weight a s*f s) volume 0 S ∧
          |(∫s in 0..S,weight a s*f s)-SignedCoefficient.H ψ|<ε := by
  have horbit:=normalized_shift hr hK
  obtain ⟨C₀,hC₀,hsource⟩:=BootstrapNormalizedSourceData.exists_bound hK horbit
  obtain ⟨b,hb,E,hE,hE1,r₀,hr₀,hr₁,S₀,hS₀,hprices⟩:=analytic_prices_small hC₀.le (half_pos hε)
  have hRatio:Tendsto (fun L:ℝ=>Real.exp (-(alpha q)*L)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (alpha q) (alpha_pos h3)
  filter_upwards [BootstrapEarlySectionRate.eventually_early_of_origin h3 hr B hB hU hδ (hb.trans (le_max_left b S₀)) hE,
    hRatio.eventually (gt_mem_nhds hr₀),eventually_gt_atTop (0:ℝ)] with L hearly hratio hL
  intro H te ts N n hq h hg hp hn hd hit ψ
  let S:=(ts-te)/tau q L n
  let a:=nativeRate h n te
  have hrat:timeRatio q L n≤r₀:=by
    apply le_trans _ hratio.le
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (mul_nonneg hL.le (alpha_pos h3).le) (Nat.cast_nonneg (α:=ℝ) n)])
  obtain ⟨hAfter,hc,hmin,he⟩:=hearly hg hp hn hd hit
  have hS:S₀≤S:=(le_max_right _ _).trans hAfter.le
  have hf:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hmin s (Ioo_subset_Icc_self hs))
  have hsmall (s:ℝ) (hs:s∈Icc (0:ℝ) (min b S)):|∫v in 0..s,a v-lambda|≤E:=
    (he s ⟨hs.1,hs.2.trans (min_le_min (le_max_left _ _) le_rfl)⟩).le
  obtain ⟨hi,hval⟩:=weighted_model (ψ:=ψ) _ horbit.1 hC₀.le hsource (timeRatio_pos q L n)
    (hrat.trans hr₁) hb (hS₀.trans hS) hE.le hE1 a (hc.integrableOn_compact isCompact_Icc) hf hsmall
  exact ⟨hi,hval.trans_lt ((hprices (timeRatio_pos q L n) hrat hS).trans_lt (half_lt_self hε))⟩


theorem eventually_model {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hK:16≤C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H te ts θ₀:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w θ₀ → n<N → outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      positive q L N n H C.hStar C.Rout (tags h)=some ts →
      ∀ψ:ℝ,let S:=(ts-te)/tau q L n
        let a:=nativeRate h n te
        let f:=actualForcing (normalizedShift r) (timeRatio q L n) ψ
        IntervalIntegrable (fun s=>weight a s*f s) volume 0 S ∧
          |(∫s in 0..S,weight a s*f s)-SignedCoefficient.H ψ|<ε := by
  filter_upwards [eventually_model_of_origin h3 hr hK B hB hU hδ hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H te ts θ₀ N n hq h w hg hp hn
  exact hgen hg (hinit hp hn) hn

end EulerLean.Patch.BootstrapSectionForcingCoefficient
