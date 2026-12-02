import EulerLean.Patch.BootstrapGrowthRatePrefix
import EulerLean.Patch.BootstrapSignedSectionTime

/-! The leading entrance and upper forcing allowance are fixed before
choosing an outgoing orbit. The later hierarchy scale absorbs the measured
orbit's deviation from the universal oscillatory forcing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUniversalGrowthModel
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open CurrentWeightedDifferenceIntegral ReceiverCoefficient ReceiverShootingPhaseInterval SourceNormalizationJetsC1
open scoped Topology

private theorem upper_primitive :
    ∃U>0,∀{K a₀ C₀:ℝ} (u:ℝ→VortexState),a₀<0 → 0<C₀ →
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
      ∀{r S ψ:ℝ},0<r → C₀*r≤1 → 0≤S → ∀a:ℝ→ℝ,IntegrableOn a (Icc 0 S) →
      (∀s∈Icc (0:ℝ) S,lambda/2≤a s) → (∫s in 0..S,weight a s*|actualForcing u r ψ s|)≤U := by
  obtain ⟨W,hW,hweight⟩:=FullAgeQuadraticWeightedCostHelper.bounds lambda_pos
  let A:=1+24*(Real.sqrt 2+1)
  have hA:0<A:=by dsimp only [A];positivity
  refine ⟨4*A*W,by positivity,?_⟩
  intro K a₀ C₀ u ha hC hsrc r S ψ hr hsmall hS a hint hrate
  have hf:ContinuousOn (actualForcing u r ψ) (Icc (0:ℝ) S):=
    (continuousOn_actualForcing ha hr (fun t ht=>(hsrc.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hlow:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤a s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hrate s (Ioo_subset_Icc_self hs))
  obtain ⟨hw,_,hInt,hPrice⟩:=hweight (s0:=1) (r:=0) hS zero_le_one le_rfl zero_le_one a hint hlow
  simp only [zero_mul,zero_add] at hInt hPrice
  have hpt (s:ℝ) (hs:s∈Icc (0:ℝ) S):weight a s*|actualForcing u r ψ s|≤A*(weight a s*(1+s)^2):=by
    have hdiff:=((hsrc.2.2.2.2.2.2.2.1 r r hr hr ψ).2.2.2.2.2 s hs.1).2.2.2.1
    rw [show r^2/r=r by field_simp] at hdiff
    have hlean:=abs_leadingForcing_le ψ s hs.1
    have habs:=abs_sub_le (actualForcing u r ψ s) (SignedCoefficient.leadingForcing ψ s) 0
    simp only [sub_zero] at habs
    have henv:|actualForcing u r ψ s|≤A*(1+s)^2:=by
      dsimp only [A]
      nlinarith only [habs,hdiff,hsmall,hlean,hs.1,Real.sqrt_nonneg 2,sq_nonneg s,
        mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg s),mul_nonneg (Real.sqrt_nonneg 2) hs.1]
    exact (mul_le_mul_of_nonneg_left henv (show 0≤weight a s from (Real.exp_pos _).le)).trans_eq (by ring)
  have hi:=intervalIntegral.integral_mono_on hS ((hw.mul hf.abs).intervalIntegrable_of_Icc hS)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hInt).const_mul A) hpt
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left hPrice hA.le).trans_eq (by ring))

theorem exists_leading :
    ∃U>0,∃sEnt>0,∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      16≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 →
      ∀(B:BootstrapRegimeComparison.Constants),B.admissible → ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q}
        {h:Pair q L N hq} {H te S:ℝ},Regime C B r h H → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let t:=time te (tau q L n)
      t S≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (t S) →
      let a:=nativeRate h n te
      ∀ψ:ℝ,let f:=actualForcing (normalizedShift r) (timeRatio q L n) ψ
      (∀v∈Icc (0:ℝ) S,(∫s in 0..v,weight a s*|f s|)≤U) ∧
      ∀z∈Icc psiMinus psiPlus,∀k:ℤ,ψ=z+(k:ℝ)*Real.pi →
      ∀v∈Icc sEnt S,7*mStar/8≤∫s in 0..v,weight a s*f s := by
  obtain ⟨U,hU,cap⟩:=upper_primitive
  obtain ⟨ent,hent,signed⟩:=ReceiverWeightReplacement.signed_model
  refine ⟨U,hU,ent,hent,?_⟩
  intro q h3 C r hr hK hu hδ B hB
  have orbit:=normalized_shift hr hK
  obtain ⟨C₀,hC₀,hsource⟩:=BootstrapNormalizedSourceData.exists_bound hK orbit
  obtain ⟨R,hR,E,hE,b,hb,model⟩:=signed _ orbit.1 hK hC₀ hsource
  have hRat:Tendsto (fun L:ℝ=>Real.exp (-(alpha q)*L)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (alpha q) (alpha_pos h3)
  filter_upwards [BootstrapGrowthRatePrefix.eventually_early h3 hr B hB hK hu hδ hb.le hE,
    hRat.eventually (gt_mem_nhds (lt_min hR (inv_pos.mpr hC₀))),eventually_gt_atTop (0:ℝ)]
    with L hrates hscale hL
  intro N n hq h H te S hg hn hd hS
  dsimp only
  intro ht hc ψ
  let a:=nativeRate h n te
  have hrn:timeRatio q L n≤ min R C₀⁻¹:=by
    apply le_trans _ hscale.le
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (mul_nonneg hL.le (alpha_pos h3).le) (Nat.cast_nonneg (α:=ℝ) n)])
  have hCr:C₀*timeRatio q L n≤1:=(mul_le_mul_of_nonneg_left (hrn.trans (min_le_right ..)) hC₀.le).trans_eq (mul_inv_cancel₀ hC₀.ne')
  obtain ⟨hcont,hfloor,hearly⟩:=hrates hg hn hd hS ht hc
  constructor
  · intro v hv
    exact cap _ orbit.1 hC₀ hsource (timeRatio_pos q L n) hCr hv.1
      a ((hcont.mono (Icc_subset_Icc le_rfl hv.2)).integrableOn_compact isCompact_Icc)
      (fun s hs=>hfloor s ⟨hs.1,hs.2.trans hv.2⟩)
  · intro z hI k hcong v hv
    have hv0:=hent.le.trans hv.1
    have hi:IntegrableOn a (Icc 0 v):=(hcont.mono (Icc_subset_Icc le_rfl hv.2)).integrableOn_compact isCompact_Icc
    have hlow:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 v)),lambda/2≤a s:=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hfloor s ⟨hs.1.le,hs.2.le.trans hv.2⟩)
    have hpre (s:ℝ) (hs:s∈Icc (0:ℝ) (min b v)):|∫t in 0..s,a t-lambda|≤E:=
      (hearly s ⟨hs.1,hs.2.trans (min_le_min le_rfl hv.2)⟩).le
    have hlower:=(model (timeRatio_pos q L n) (hrn.trans (min_le_left ..)) le_rfl hv.1 hI a hi hlow hpre).2.2.2.1
    rw [(MaterialReceiverSectionPhase.at_mod_pi (normalizedShift r) (timeRatio q L n) ψ z k hcong).1]
    exact hlower

end EulerLean.Patch.BootstrapUniversalGrowthModel
