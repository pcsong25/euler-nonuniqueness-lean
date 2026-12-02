import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Patch.SourceCompactLabelGeometry
import EulerLean.Patch.ClippedScalarRadius
import EulerLean.Patch.AdaptedParameterScalarC0
import EulerLean.Patch.MovingMatchingScalarC1
import EulerLean.Euler.ConvectionIntegration
import EulerLean.Foundation.LocalACScalarComposition

/-!
# Original essential-label regularity from matching interior C1 fields

Source PDF pp.79--80. The SAME original bounded continuous Osgood drift
constructs its continuous classical representative, with actual original
flow agreement before all times. Genuine density-measure supports and
transport give ALL-essential-label geometry and actual parameter AC.

The literal even scalar and its clips are CLOSED jointly C0 and AC on
EVERY compact INTERIOR band, including centroid visits. Matching C1 on
the genuine moving receiver proves the scalar C1 there; no Pe time jet
is used. ONE conull time set precedes ALL labels and all positive clips
and barriers. No global closed label/max AC or support bound is claimed.
-/

noncomputable section
namespace EulerLean.Patch.MatchingSourceLabelRegularityC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
  AdaptedParameterScalar AdaptedRateDecomposition SupportRadiusMaterialRate
  SourceEssentialSupport CompactLabelScalarMaximum ClippedScalarRadius
open scoped ENNReal Topology NNReal

private theorem spatial_properties {P : Plane → ℝ} {V : Plane → Plane} {S : Set Plane}
    (hS : IsOpen S) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hmatch : ∀ x ∈ S, perp (gradient P x) = V x) :
    ContDiffOn ℝ (⊤ : ℕ∞) V S ∧
      ∀ x ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ V x).toLinearMap = 0 := by
  refine ⟨(ConvectionIntegration.contDiff_streamTest hP).contDiffOn.congr
    (fun x hx => (hmatch x hx).symm), ?_⟩
  intro x hx
  have he : V =ᶠ[𝓝 x] ConvectionIntegration.streamTest P := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact (hmatch y hy).symm
  rw [he.fderiv_eq]
  exact ConvectionIntegration.trace_fderiv_streamTest hP x

private theorem continuous_clippedRoot (δ : ℝ) : Continuous (clippedRoot δ) := by
  exact (continuous_const.max continuous_id).rpow_const (fun _ => Or.inr (by norm_num))

private theorem ac_clippedRoot {m : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (hm : AbsolutelyContinuousOnInterval m a b) :
    AbsolutelyContinuousOnInterval (fun t => clippedRoot δ (m t)) a b := by
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hm.continuousOn
  obtain ⟨L,hLip⟩ := exists_lipschitzOn_clippedRoot hδ (-M) M
  apply IntegratedGronwall.absolutelyContinuous_comp_lipschitzOn hm hLip
  intro t ht
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ht)

private theorem matching_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {T r : ℝ} {β : ℝ → Plane}
    (hb : ContinuousOn β (Ioo (0 : ℝ) T)) {V : ℝ × Plane → Plane}
    (hV : ContDiffOn ℝ 1 V {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (β p.1) (3*r)})
    {P : ℝ × Plane → ℝ} (hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hmatch : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.ball (β t) (3*r),
      perp (gradient (fun z => P (t,z)) x) = V (t,x)) :
    let O := {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (β p.1) (3*r)}
    IsOpen O ∧ ContDiffOn ℝ 1 (scalar ε i P) (domain i O) := by
  let O := {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (β p.1) (3*r)}
  have hDist : ContinuousOn (fun p : ℝ × Plane => dist p.2 (β p.1))
      (Ioo (0 : ℝ) T ×ˢ univ) := continuous_dist.comp_continuousOn
    (continuousOn_snd.prodMk (hb.comp continuousOn_fst (fun _ hp => hp.1)))
  have hOpen : IsOpen O := by
    have hh := hDist.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio : IsOpen (Iio (3*r)))
    convert! hh using 1
    ext p
    simp only [O,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_univ,and_true,mem_preimage,mem_Iio,Metric.mem_ball]
  have hSpatial (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :=
    spatial_properties Metric.isOpen_ball (hPSlice t) (hmatch t ht)
  exact ⟨hOpen,MovingMatchingScalarC1.contDiffOn_scalar ε i hOpen hV
    (fun t ht => (hSpatial t ht).1) (fun t ht => (hSpatial t ht).2)
    (fun t _ => (hPSlice t).differentiable (by simp) |>.differentiableOn)
    (fun p ht hx => hmatch p.1 ht p.2 hx)⟩

private theorem clipped_jet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {P : ℝ × Plane → ℝ}
    {a : ℝ → Parameters ι} {a' : Parameters ι} {γ : ℝ → Plane} {v : Plane} {t δ B : ℝ}
    (hδ : 0 < δ) (ha : HasDerivAt a a' t) (hγ : HasDerivAt γ v t) (hδB : δ ≤ B)
    (hB : B < clippedRoot δ (scalar ε i P (a t, γ t)))
    (hScalar : ContDiffAt ℝ 1 (scalar ε i P) (a t, γ t)) :
    HasDerivAt (fun s => clippedRoot δ (scalar ε i P (a s, γ s)))
      (fderiv ℝ (physicalRadius ε i P) (a t, γ t) (a',v)) t := by
  let r := fun s => physicalRadius ε i P (a s, γ s)
  have hr (s : ℝ) : 0 ≤ r s := PositiveAdaptedMaximum.physicalRadius_nonneg ε i P (a s) (γ s)
  have hB' : B < clippedRoot δ (r t ^ 24) := by
    simpa only [r, PositiveAdaptedMaximum.physicalRadius_pow] using hB
  have hBr := radius_lt_of_barrier_lt hδ (hr t) hδB hB'
  have hm : 0 < scalar ε i P (a t, γ t) := by
    rw [← PositiveAdaptedMaximum.physicalRadius_pow]
    exact pow_pos (hδ.trans_le (hδB.trans hBr.le)) _
  have hroot : ContDiffAt ℝ 1 (fun z : ℝ => z ^ (1/24 : ℝ))
      (scalar ε i P (a t, γ t)) := Real.contDiffAt_rpow_const_of_ne hm.ne'
  have he : physicalRadius ε i P = fun q => (scalar ε i P q) ^ (1/24 : ℝ) :=
    funext fun q => PositiveAdaptedMaximum.physicalRadius_eq_root ε i P q.1 q.2
  have hR : DifferentiableAt ℝ (physicalRadius ε i P) (a t, γ t) := by
    rw [he]
    exact (hroot.comp _ hScalar).differentiableAt (by norm_num)
  have hjet := hR.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hγ)
  have hc := (hasDerivAt_clippedRoot_of_radius_jet hδ hr hδB hB' hjet).2.2
  simpa only [r, PositiveAdaptedMaximum.physicalRadius_pow] using hc

theorem label_regularity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T r ell R U A C : ℝ} (hT : 0 < T) (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hRr : R < r) (hU : 0 ≤ U) (hA : 0 < A) (hC : 0 ≤ C)
    (hrange : 1 + 2 * U * T ≤ A)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (hmod : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y, ‖x - y‖ ≤ A →
      ‖u t x - u t y‖ ≤ C * Osgood.osgoodModulus A ‖x - y‖)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, j ≠ i → ell ≤ ‖centers μ i t - centers μ j t‖)
    {Ω : ℝ → ℝ} (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (ε : ι → ℝ) {P : ℝ × Plane → ℝ} (hP : Continuous P)
    (hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t,x)))
    (hDP : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => P (p.1,x)) p.2))
    (hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (hmatch : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (3*r),
      perp (gradient (fun z => P (t,z)) x) = ClusterVarianceDynamics.exteriorField ε μ u t x) :
    let Z := IntervalContinuousFlow.forward T u
    let W := IntervalContinuousFlow.inverse T u
    let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
    let M := fun i t x => scalar ε i P (a t, Z t x)
    Continuous (fun p : Icc (0 : ℝ) T × Plane => Z p.1 p.2) ∧
      (∀ x, ContDiff ℝ 1 (fun t => Z t x)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun s => Z s x) (u t (Z t x)) t) ∧
      Flow.IsInvertibleRegularLagrangianFlowOn T u Z W ∧
      (∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) T, X t x = Z t x) ∧
      (∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) Z) ∧
      AbsolutelyContinuousOnInterval a 0 T ∧
      (∀ i, IsCompact (essentialSupport (μ₀ i)) ∧ (essentialSupport (μ₀ i)).Nonempty ∧
        (∀ᵐ x ∂(volume : Measure Plane), x ∉ essentialSupport (μ₀ i) → μ₀ i x = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ essentialSupport (μ₀ i),
          Z t x ∈ Metric.closedBall (centers μ i t) R ∧ (a t, Z t x) ∈ domain i univ) ∧
        IsCompact (tube a Z T (essentialSupport (μ₀ i))) ∧
        ContinuousOn (fun p : ℝ × Plane => M i p.1 p.2) (Icc (0 : ℝ) T ×ˢ essentialSupport (μ₀ i)) ∧
        (∀ δ > 0, ContinuousOn (fun p : ℝ × Plane => clippedRoot δ (M i p.1 p.2))
          (Icc (0 : ℝ) T ×ˢ essentialSupport (μ₀ i))) ∧
        ∀ l ∈ Ioo (0 : ℝ) T, ∀ d ∈ Ioo (0 : ℝ) T, l ≤ d →
          ∀ x ∈ essentialSupport (μ₀ i),
            AbsolutelyContinuousOnInterval (fun t => M i t x) l d ∧
            ∀ δ > 0, AbsolutelyContinuousOnInterval (fun t => clippedRoot δ (M i t x)) l d) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ∀ i, ∀ x ∈ essentialSupport (μ₀ i),
        HasDerivAt (fun s => M i s x)
          (fderiv ℝ (scalar ε i P) (a t, Z t x) (deriv a t, u t (Z t x))) t ∧
        ∀ δ > 0, ∀ B : ℝ, δ ≤ B → B < clippedRoot δ (M i t x) →
          HasDerivAt (fun s => clippedRoot δ (M i s x))
            (fderiv ℝ (physicalRadius ε i P) (a t, Z t x) (deriv a t, u t (Z t x))) t) := by
  let Z := IntervalContinuousFlow.forward T u
  let W := IntervalContinuousFlow.inverse T u
  let a := parameterPath (centers μ) (TransportedSupportRadiusRate.angle Ω) Ω
  let M := fun i t x => scalar ε i P (a t, Z t x)
  have hZ := IntervalContinuousFlow.continuous_forward_inverse hT hU hA hC hrange hu hspeed hmod
  have hClassical (x : Plane) : ContDiff ℝ 1 (fun t => Z t x) :=
    IntervalContinuousFlow.contDiff_forward hT hU hA hC hrange hu hspeed hmod x
  have hODE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      HasDerivAt (fun s => Z s x) (u t (Z t x)) t :=
    IntervalContinuousFlow.hasDerivAt_forward hT hU hA hC hrange hu hspeed hmod ht x
  have hflowZ : Flow.IsInvertibleRegularLagrangianFlowOn T u Z W :=
    IntervalContinuousFlow.regularLagrangianFlow hT hU hA hC hrange hu hspeed hmod hflow
  have htransportZ (i : ι) : Flow.ExactTransportOn T (μ i) (μ₀ i) Z :=
    IntervalContinuousFlow.exactTransport_forward hT hU hA hC hrange hu hspeed hmod hflow (htransport i)
  have hZjoint : ContinuousOn (Function.uncurry Z) (Icc (0 : ℝ) T ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hZ.1.comp (show Continuous (fun p : Icc (0 : ℝ) T ×ˢ (univ : Set Plane) =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) T), p.1.2)) by fun_prop)
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hGeometry := SourceCompactLabelGeometry.geometry hT hell hrl hRr hflowZ htransportZ
    h1 hpos hmass hc hμ huAE hU hspeed hZjoint hs hsep hΩ
  have ha : AbsolutelyContinuousOnInterval a 0 T := hGeometry.1
  have haC : ContinuousOn a (Icc (0 : ℝ) T) := ha.continuousOn.mono Icc_subset_uIcc
  have hbC (i : ι) : ContinuousOn (centers μ i) (Ioo (0 : ℝ) T) := by
    have hh := (IntervalCentroidTransport.centroid_transport hT hflowZ (htransportZ i)
      (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) huAE hU hspeed).2.1
    exact hh.continuousOn.mono (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
  let O := fun i => {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)}
  have hMatching (i : ι) := matching_scalar ε i (hbC i) (hV i) hPSlice
    (fun t ht => hmatch i t (Ioo_subset_Icc_self ht))
  have hOpen (i : ι) : IsOpen (O i) := (hMatching i).1
  have hScalar (i : ι) : ContDiffOn ℝ 1 (scalar ε i P) (domain i (O i)) :=
    (hMatching i).2
  have hInside (i : ι) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : Plane)
      (hx : x ∈ essentialSupport (μ₀ i)) : (a t, Z t x) ∈ domain i (O i) := by
    have hd := (hGeometry.2 i).2.2.2.1 t (Ioo_subset_Icc_self ht) x hx
    refine ⟨⟨ht,?_⟩,⟨ht,Metric.mem_ball_self (by positivity)⟩,hd.2.2.2⟩
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hd.1).trans_lt (by linarith : R < 3*r))
  have hMClosed (i : ι) : ContinuousOn (fun p : ℝ × Plane => M i p.1 p.2)
      (Icc (0 : ℝ) T ×ˢ essentialSupport (μ₀ i)) := by
    have hPC0 := AdaptedParameterScalarC0.continuousOn_scalar ε i (U := univ) hP.continuousOn
      (fun p _ => (hPSlice p.1).differentiable (by simp) p.2) hDP.continuousOn
    have hMap : ContinuousOn (fun p : ℝ × Plane => (a p.1, Z p.1 p.2))
        (Icc (0 : ℝ) T ×ˢ essentialSupport (μ₀ i)) :=
      (haC.comp continuousOn_fst (fun _ hp => hp.1)).prodMk
        (hZjoint.mono (prod_mono_right (subset_univ _)))
    exact hPC0.comp hMap (fun p hp => ((hGeometry.2 i).2.2.2.1 p.1 hp.1 p.2 hp.2).2)
  have hMLocal (i : ι) (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) T) (d : ℝ) (hd : d ∈ Ioo (0 : ℝ) T)
      (hld : l ≤ d) (x : Plane) (hx : x ∈ essentialSupport (μ₀ i)) :
      AbsolutelyContinuousOnInterval (fun t => M i t x) l d := by
    have hSub : uIcc l d ⊆ uIcc (0 : ℝ) T := by
      simpa only [uIcc_of_le hld,uIcc_of_le hT.le] using Icc_subset_Icc hl.1.le hd.2.le
    have hCurve : AbsolutelyContinuousOnInterval (fun t => (a t, Z t x)) l d :=
      absolutelyContinuousOnInterval_prodMk (ha.mono hSub)
        (hClassical x).contDiffOn.absolutelyContinuousOnInterval
    have hImg : MapsTo (fun t => (a t, Z t x)) (uIcc l d) (domain i (O i)) := by
      intro t ht
      rw [uIcc_of_le hld] at ht
      exact hInside i t ⟨hl.1.trans_le ht.1,ht.2.trans_lt hd.2⟩ x hx
    change AbsolutelyContinuousOnInterval ((scalar ε i P) ∘ (fun t => (a t, Z t x))) l d
    exact LocalACScalarComposition.comp_contDiffOn
      (E := Parameters ι × Plane) (γ := fun t => (a t, Z t x)) (a := l) (b := d)
      (φ := scalar ε i P) (U := domain i (O i))
      hCurve (isOpen_domain i (hOpen i)) (hScalar i) hImg
  refine ⟨hZ.1,hClassical,hODE,hflowZ,
    IntervalContinuousFlow.flow_eq_forward hT hU hA hC hrange hu hspeed hmod hflow,
    htransportZ,ha,?_,?_⟩
  · intro i
    have hKi := hGeometry.2 i
    exact ⟨hKi.1,hKi.2.1,hKi.2.2.1,hKi.2.2.2.1,hKi.2.2.2.2,hMClosed i,
      fun δ _ => (continuous_clippedRoot δ).comp_continuousOn (hMClosed i),
      fun l hl d hd hld x hx => ⟨hMLocal i l hl d hd hld x hx,
        fun δ hδ => ac_clippedRoot hδ (hMLocal i l hl d hd hld x hx)⟩⟩
  · have hda : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt a (deriv a t) t := by
      filter_upwards [ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.filter_mono
        (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_Ioo] with t ht htm
      exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
    filter_upwards [hda,ae_restrict_mem measurableSet_Ioo] with t hta htm
    intro i x hx
    have hSD : ContDiffAt ℝ 1 (scalar ε i P) (a t, Z t x) :=
      (hScalar i).contDiffAt ((isOpen_domain i (hOpen i)).mem_nhds (hInside i t htm x hx))
    have hγ := hODE t (Ioo_subset_Icc_self htm) x
    refine ⟨?_,?_⟩
    · simpa only [M,Function.comp_def] using
        (hSD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hta.prodMk hγ)
    · exact fun δ hδ B hδB hB => clipped_jet ε i hδ hta hγ hδB hB hSD

end EulerLean.Patch.MatchingSourceLabelRegularityC1
