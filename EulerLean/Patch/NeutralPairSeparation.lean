import EulerLean.Patch.NeutralPairVarianceConcentration
import EulerLean.Euler.IntervalFlowRestriction

/-!
# Genuine neutral-pair centroid displacement on a stopped interval

Source: Section7.2, PDF pp.80--81. The actual common mutual velocity
cancels from the difference of the TWO transported centroids. True
absolute continuity, integrable rates and scalar FTC through the real
coordinate maps give the vector FTC, before the A/H estimate is integrated.
The final local-stream wrapper derives its variance bound from the proved
pair-energy/deficit concentration theorem. No translation-defect or
rotation budget is used. Stopped support/separation remain explicit;
neither a hitting-time assertion nor the full Lemma3.3 is claimed.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairSeparation

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport
open scoped ENNReal Topology

/-- Genuine vector FTC for an actual AC plane curve and integrable a.e.
derivative, obtained from the primary REAL AC FTC on both coordinates. -/
theorem integral_eq_sub_of_ac {T : ℝ} (hT : 0 ≤ T) {f v : ℝ → Plane}
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hv : Integrable v ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt f (v t) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : (∫ s in 0..t, v s) = f t - f 0 := by
  have hvi : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hv.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  have hlin (L : Plane →L[ℝ] ℝ) : L (∫ s in 0..t, v s) = L (f t - f 0) := by
    have hh := IntervalClusterEnergy.energyLaw_of_ac_derivative hT
      (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf L)
      (hd.mono fun s hs => L.hasFDerivAt.comp_hasDerivAt s hs)
    rw [← L.intervalIntegral_comp_comm hvi, map_sub]
    have he := hh.2.2.2 t ht
    linarith only [he]
  exact Complex.ext (hlin Complex.reCLM) (hlin Complex.imCLM)

/-- A genuine supplied source budget controls A+H on every initial
physical subinterval. Measurability of A and H is retained explicitly
before domination proves integrability. -/
theorem cost_from_budget {T δ : ℝ} (hT : 0 ≤ T) {A B H : ℝ → ℝ}
    (hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (hi : Integrable (NeutralPairVarianceConcentration.budget A B H)
      ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hb : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ) :
    Integrable (fun t => A t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (∫ s in 0..t, A s + H s) ∧ (∫ s in 0..t, A s + H s) ≤ δ := by
  have hn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t + H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => add_nonneg (hA0 t ht) (hH0 t ht)
  have hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)),
      A t + H t ≤ NeutralPairVarianceConcentration.budget A B H t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [NeutralPairVarianceConcentration.budget]
    linarith only [hB0 t ht, sq_nonneg (H t)]
  have hcost := hi.mono_nonneg (hA.add hH) hn hbound
  have hwhole : (∫ s in 0..T, A s + H s) ≤ δ := by
    have hm := integral_mono_ae hcost hi hbound
    have hm' : (∫ s in 0..T, A s + H s) ≤
        ∫ s in 0..T, NeutralPairVarianceConcentration.budget A B H s := by
      simpa only [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc, Pi.add_apply] using hm
    exact hm'.trans hb
  refine ⟨hcost, fun t ht => ?_⟩
  exact (IntervalFlowRestriction.nonneg_budget_restrict ht.1 ht.2 hcost hn hwhole).2.2

/-- The variance-bound intermediate. The final theorem below obtains
that bound from actual pair energy and transport. This theorem already
derives BOTH centroid jets on ONE conull set, the difference's real
vector FTC and its actual displacement; no differential law is assumed. -/
theorem displacement_of_variance {T η R ellMinus ellPlus Cvar δ : ℝ}
    (hT : 0 < T) (hR : 0 < R) (hMinus : 0 < ellMinus) (hPlus : 0 ≤ ellPlus)
    (hRell : R ≤ ellMinus / 16) (hCvar : 0 ≤ Cvar)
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
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (hvar : ∀ t ∈ Icc (0 : ℝ) T, variance (μ 0 t) + variance (μ 1 t) ≤ Cvar * η ^ 2)
    (A H : ℝ → ℝ)
    (hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t) (hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (hcost : Integrable (fun t => A t + H t) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hbudget : (∫ s in 0..T, A s + H s) ≤ δ)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R → ContDiffAt ℝ 2 (V t) x)
    (hHess : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R →
      ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t)
    (hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖) :
    (∀ i, AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        (∀ i, HasDerivAt (centroid (μ i)) (pairRate μ V i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ V t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        separation μ t - separation μ 0 = ∫ s in 0..t, differenceRate μ V s ∧
        ‖separation μ t - separation μ 0‖ ≤ (2 * ellPlus + Cvar * η ^ 2) * δ := by
  have hd := transported_dynamics hT hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed hfield
  have hcoef : 0 ≤ 2 * ellPlus + Cvar * η ^ 2 := by positivity
  have hcost0 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), 0 ≤ A t + H t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => add_nonneg (hA0 t ht) (hH0 t ht)
  have hrate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖differenceRate μ V t‖ ≤ (2 * ellPlus + Cvar * η ^ 2) * (A t + H t) := by
    have hb := differenceRate_bound_at (fun i => (hd.1 t ht i).1) (fun i => (hd.1 t ht i).2.1)
      (fun i => (hd.1 t ht i).2.2.1) (fun i => (hd.1 t ht i).2.2.2) hR
      (norm_pos_iff.mp ((half_pos hMinus).trans_le (hsep t ht).1))
      (hRell.trans (by linarith [(hsep t ht).1])) (hs t ht) (hV t ht) (hHess t ht) (hcross t ht)
    have h1 := mul_le_mul_of_nonneg_left (hsep t ht).2 (hA0 t ht)
    have h2 := mul_le_mul_of_nonneg_left (hvar t ht) (hH0 t ht)
    have h3 := mul_nonneg (mul_nonneg hCvar (sq_nonneg η)) (hA0 t ht)
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hPlus) (hH0 t ht)
    nlinarith only [hb, h1, h2, h3, h4]
  refine ⟨fun i => (hd.2.1 i).2, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2, fun t ht => ?_⟩
  have hFTC := integral_eq_sub_of_ac hT.le hd.2.2.1 hd.2.2.2.1
    (hd.2.2.2.2.mono fun _ hh => hh.2) ht
  refine ⟨hFTC.symm, ?_⟩
  rw [← hFTC]
  have hcostt := IntervalFlowRestriction.nonneg_budget_restrict ht.1 ht.2 hcost hcost0 hbudget
  have hgi : IntervalIntegrable (fun s => (2 * ellPlus + Cvar * η ^ 2) * (A s + H s)) volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hcostt.1).const_mul _
  calc
    _ ≤ ∫ s in 0..t, (2 * ellPlus + Cvar * η ^ 2) * (A s + H s) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ hgi
      exact Eventually.of_forall fun s hs => hrate s ⟨hs.1.le, hs.2.trans ht.2⟩
    _ = (2 * ellPlus + Cvar * η ^ 2) * ∫ s in 0..t, A s + H s := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcostt.2.2.2 hcoef

/-- One radius, small budget threshold, core threshold and constant precede
ALL data. The variance estimate is DERIVED from actual pair-energy
transport and deficit absorption. The resulting actual centroid FTC
strictly improves BOTH stopped separation inequalities; no crossing,
hitting time or future improvement is assumed. -/
theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus)
    (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ > 0, δ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C > 0,
      ∀ {η T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hT : 0 < T)
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (_hc : ∀ i, HasCompactSupport (μ₀ i))
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (_hU : 0 ≤ U) (_hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ellMinus / 2 ≤ ‖separation μ t‖ ∧ ‖separation μ t‖ ≤ 2 * ellPlus)
    (_hinitSep : ellMinus ≤ ‖separation μ 0‖ ∧ ‖separation μ 0‖ ≤ ellPlus)
    (P : ℝ × Plane → ℝ) {K S : Set (ℝ × Plane)}
    (_hK : IsCompact K) (_hS : IsOpen S) (_hKS : K ⊆ S) (_hP : ContDiffOn ℝ 3 P S)
    (_hTube : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      μ i t x ≠ 0 → (t, x) ∈ K)
    (_hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, (t, centers μ i t) ∈ K)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (exterior μ u)) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane
      (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)) p).toLinearMap = 0)
    (_hstream : ∀ p ∈ S, perp (gradient (fun y : Plane => P (p.1, y)) p.2) = exterior μ u p.1 p.2)
    (J : ℝ → Set ℝ) (_hJ : ∀ t ∈ Icc (0 : ℝ) T, IsOpen (J t))
    (_htJ : ∀ t ∈ Icc (0 : ℝ) T, t ∈ J t)
    (_hJS : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, J t ×ˢ Metric.ball (centroid (μ i) t) (2 * R) ⊆ S)
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hH : AEStronglyMeasurable H ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * R →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t)
    (_hDH : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * R →
      ‖fderiv ℝ (fderiv ℝ (exterior μ u t)) x‖ ≤ H t)
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
      (∀ i, AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ (exterior μ u)) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        (∀ i, HasDerivAt (centroid (μ i)) (pairRate μ (exterior μ u) i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ (exterior μ u) t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        separation μ t - separation μ 0 = ∫ s in 0..t, differenceRate μ (exterior μ u) s ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus ∧
        (∑ i, variance (μ i t)) ≤ C * η ^ 2 := by
  have hPlus : 0 ≤ ellPlus := hMinus.le.trans hOrder
  obtain ⟨R, hR, hRr, hRl, δv, hδv, hδv1, η₀, hη₀, hη01, hη0R, Cv, hCv, hVariance⟩ :=
    NeutralPairVarianceConcentration.exists_constants hr (half_pos hMinus) hA₀ hCinit
  let δs := ellMinus / (8 * (1 + 2 * ellPlus + Cv))
  have hδs : 0 < δs := by dsimp only [δs]; positivity
  let δ := min δv δs
  have hδ : 0 < δ := lt_min hδv hδs
  have hR32 : R ≤ ellMinus / 32 := by convert! hRl using 1; ring
  refine ⟨R, hR, hRr, hR32, δ, hδ, (min_le_left _ _).trans hδv1,
    η₀, hη₀, hη01, hη0R, 2 + Cv, by linarith only [hCv], ?_⟩
  intro η T hη hηη hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep hinitSep P K S hK hS hKS hP hTube hCenters hV hdiv hstream
    J hJ htJ hJS A B H hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hcross hbudgeti hbudget
  have hVary := hVariance hη hηη hT μ μ₀ hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu hU hspeed hs (fun t ht => (hsep t ht).1) P hK hS hKS hP hTube hCenters hV hdiv hstream
    J hJ htJ hJS A B H hA hB hA0 hB0 hH0 hsup hDA hDB hcross hbudgeti
    (hbudget.trans (min_le_left _ _))
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : variance (μ 0 t) + variance (μ 1 t) ≤ Cv * η ^ 2 := by
    have hh := (hVary.2 t ht).1
    have hd0 := ((hVary.2 t ht).2 0).2
    have hd1 := ((hVary.2 t ht).2 1).2
    simp only [Fin.sum_univ_two] at hh
    linarith only [hh, hd0, hd1, abs_nonneg (NeutralPairEnergyTransport.energy η μ P t)]
  have hcost := cost_from_budget hT.le hA hH hA0 hB0 hH0 hbudgeti hbudget
  have hfield (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + exterior μ u t x := by
    dsimp only [exterior, ClusterVarianceDynamics.exteriorField, ClusterVarianceDynamics.clusterVorticity]
    rw [vorticity_eq]
    abel
  have hVslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * R) : ContDiffAt ℝ 2 (exterior μ u t) x := by
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centroid (μ i) t) (2 * R)) :=
      (hV.mono (hJS t ht i)).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨htJ t ht, hy⟩)
    exact (hv.contDiffAt (Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hx))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd := displacement_of_variance hT hR hMinus hPlus (hR32.trans (by linarith)) hCv.le
    hflow htransport h1 hTop hpos hmass hc hμ hu hU hspeed hfield hs hsep hvar A H hA0 hH0
    hcost.1 ((hcost.2 T ⟨hT.le, le_rfl⟩).2) hVslice hDH hcross
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun t ht => ?_⟩
  have hg := (hd.2.2.2.2 t ht).2
  have hη1 : η ≤ 1 := hηη.le.trans hη01.le
  have hηsq : η ^ 2 ≤ 1 := by nlinarith only [hη.le, hη1]
  have hsmall : ‖separation μ t - separation μ 0‖ ≤ ellMinus / 8 := by
    calc
      _ ≤ (2 * ellPlus + Cv * η ^ 2) * δ := hg
      _ ≤ (1 + 2 * ellPlus + Cv) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ.le
        nlinarith only [mul_le_mul_of_nonneg_left hηsq hCv.le]
      _ ≤ (1 + 2 * ellPlus + Cv) * δs :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ellMinus / 8 := by dsimp only [δs]; field_simp
  have hlo : ‖separation μ 0‖ - ‖separation μ t‖ ≤ ‖separation μ t - separation μ 0‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le (separation μ 0) (separation μ t)
  have hhi := norm_sub_norm_le (separation μ t) (separation μ 0)
  refine ⟨(hd.2.2.2.2 t ht).1, ?_, by linarith only [hsmall, hlo, hinitSep.1, hMinus],
    by linarith only [hsmall, hhi, hinitSep.2, hMinus, hOrder], ?_⟩
  · exact hg.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hCv.le hPlus, sq_nonneg η]) hδ.le)
  · have hv := hvar t ht
    simp only [Fin.sum_univ_two]
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hCv]) (sq_nonneg η))

end EulerLean.Patch.NeutralPairSeparation
