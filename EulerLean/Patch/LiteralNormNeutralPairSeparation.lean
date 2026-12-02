import EulerLean.Patch.NeutralPairSourceNorms
import EulerLean.Patch.SourceNeutralPairSeparation

/-!
# Neutral-pair separation with the literal source norms and actual cost

Source: Lemma3.3, PDF page25 and Section7.2. The only coefficient
assumptions are the numerical bounds on the actual A=max(spatial
L-infinity norm,cross-center quotient) and integral(A+B+H+H²). Genuine
finite local norms, coefficient measurability, budget integrability and
all derivative/cross-center estimates follow from the same transported
centroids and original smooth exterior field.

ONE radius, eta threshold, small-cost threshold and C>=1 precede ALL
data and the caller's arbitrary positive delta. Variance and strict
separation follow from the existing stopped theorem; the actual vector
FTC is then bounded again using the CALLER'S delta, rather than the fixed
threshold. The uniform constraint C*(ellPlus+eta0²)*delta0<=ellMinus/4 is
also proved. Positive time and stopped support/separation remain explicit;
neither the support bootstrap nor full Lemma3.3 is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.LiteralNormNeutralPairSeparation

open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics
open scoped ENNReal Topology

theorem exists_constants {r ellMinus ellPlus A₀ Cinit : ℝ} (hr : 0 < r) (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) (hrl : r ≤ ellMinus / 8) (hA₀ : 0 ≤ A₀) (hCinit : 0 ≤ Cinit) :
    ∃ R > 0, R < r ∧ R ≤ ellMinus / 32 ∧ ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∃ η₀ > 0, η₀ < 1 ∧ η₀ < R ∧ ∃ C ≥ 1,
      C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 ∧
      ∀ {η δ T : ℝ} (_hη : 0 < η) (_hηη : η < η₀) (_hδ : 0 < δ) (_hδδ : δ ≤ δ₀) (_hT : 0 < T)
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
    (V : ℝ → Plane → Plane)
    (_hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (ClusterVarianceDynamics.clusterVorticity strengths μ t) x + V t x)
    {S : Set (ℝ × Plane)} (_hS : IsOpen S)
    (_hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (_hdiv : ∀ p ∈ S, LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (_hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, x ∈ Metric.closedBall (centers μ i t) (2 * r) → (t, x) ∈ S)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, NeutralPairSourceNorms.spatialNorm r (centers μ) V t ≤ A₀)
    (_hbudget : (∫ t in 0..T, NeutralPairSourceNorms.budget r (centers μ) V t) ≤ δ),
      (∀ i, AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        (∀ i, HasDerivAt (centroid (μ i)) (pairRate μ V i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ V t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        separation μ t - separation μ 0 = ∫ s in 0..t, differenceRate μ V s ∧
        ‖separation μ t - separation μ 0‖ ≤ C * (ellPlus + η ^ 2) * δ ∧
        C * (ellPlus + η ^ 2) * δ ≤ ellMinus / 4 ∧
        ellMinus / 2 < ‖separation μ t‖ ∧ ‖separation μ t‖ < 2 * ellPlus ∧
        (∑ i, (variance (μ i t) + deficit η (μ i t))) ≤ C * η ^ 2 ∧
        ∀ i, 0 ≤ variance (μ i t) ∧ 0 ≤ deficit η (μ i t) := by
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  obtain ⟨R, hR, hRr, hRl, δp, hδp, hδp1, η₀, hη₀, hη01, hη0R, Cp, hCp, hParent⟩ :=
    SourceNeutralPairSeparation.exists_constants hr hMinus hOrder hrl hA₀ hCinit
  let C := 2 + Cp
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCp]
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hden : 0 < C * (ellPlus + η₀ ^ 2) := mul_pos hC (add_pos_of_pos_of_nonneg hPlus (sq_nonneg η₀))
  let δs := (ellMinus / 4) / (C * (ellPlus + η₀ ^ 2))
  let δ₀ := min δp δs
  have hδs : 0 < δs := div_pos (by positivity) hden
  have hδ₀ : 0 < δ₀ := lt_min hδp hδs
  have hsmall : C * (ellPlus + η₀ ^ 2) * δ₀ ≤ ellMinus / 4 := by
    calc
      _ ≤ C * (ellPlus + η₀ ^ 2) * δs := mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
      _ = ellMinus / 4 := mul_div_cancel₀ _ hden.ne'
  refine ⟨R, hR, hRr, hRl, δ₀, hδ₀, (min_le_left _ _).trans hδp1,
    η₀, hη₀, hη01, hη0R, C, hC1, hsmall, ?_⟩
  intro η δ T hη hηη hδ hδδ hT μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass hc hinit
    hμ hu U hU hspeed hs hsep hinitSep V hfield S hS hV hdiv hTube hsup hbudget
  let A := NeutralPairSourceNorms.spatialNorm r (centers μ) V
  let B := NeutralPairSourceNorms.materialNorm r (centers μ) V
  let H := NeutralPairSourceNorms.hessianNorm r (centers μ) V
  obtain ⟨_, _, _, hA, hB, hH, hBudgetI, hbounds⟩ :=
    NeutralPairSourceNorms.coefficient_certificates hr hT (half_pos hMinus) hflow htransport
      (fun i => memLp_one_iff_integrable.mp (h1 i)) hc hμ hu hU hspeed
      (fun t ht => (hsep t ht).1) hS hV hTube
  have hA0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ A t := (hbounds t ht).1.1
  have hB0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ B t := (hbounds t ht).1.2.1
  have hH0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ H t := (hbounds t ht).1.2.2
  have hclosed (t : ℝ) (i : Fin 2) (x : Plane) (hx : ‖x - centroid (μ i) t‖ < 2 * r) :
      x ∈ Metric.closedBall (centers μ i t) (2 * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x - centroid (μ i) t‖ ≤ 2 * r
    exact hx.le
  have hDA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * r) : ‖fderiv ℝ (V t) x‖ ≤ A t :=
    ((hbounds t ht).2.2 i i x (hclosed t i x hx)).1
  have hDB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ j) t‖ < 2 * r) :
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (-kernel (separation μ t) + V t (centroid (μ i) t)) (t, x)‖ ≤ B t :=
    ((hbounds t ht).2.2 i j x (hclosed t j x hx)).2.1
  have hDH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * r) : ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H t :=
    ((hbounds t ht).2.2 i i x (hclosed t i x hx)).2.2
  have hcross (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖ :=
    (hbounds t ht).2.1
  have hp := hParent hη hηη hT μ μ₀ hflow htransport h1 hTop hpos hheight hmass hc hinit hμ hu hU hspeed
    hs hsep hinitSep V hfield hS hV hdiv hTube A B H hA hB hH hA0 hB0 hH0 hsup hDA hDB hDH hcross
    hBudgetI (hbudget.trans (hδδ.trans (min_le_left _ _)))
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : variance (μ 0 t) + variance (μ 1 t) ≤ Cp * η ^ 2 := by
    obtain ⟨_, _, _, _, hv, hpos⟩ := hp.2.2.2.2 t ht
    have hd0 := (hpos 0).2
    have hd1 := (hpos 1).2
    simp only [Fin.sum_univ_two] at hv
    linarith only [hv, hd0, hd1]
  have hcost := NeutralPairSeparation.cost_from_budget hT.le hA hH hA0 hB0 hH0 hBudgetI hbudget
  have hfield' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Plane) :
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x := by
    simpa only [ClusterVarianceDynamics.clusterVorticity, vorticity_eq] using hfield t ht x
  have hVslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) (x : Plane)
      (hx : ‖x - centroid (μ i) t‖ < 2 * R) : ContDiffAt ℝ 2 (V t) x := by
    have hm : (t, x) ∈ S := hTube t ht i x (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖x - centroid (μ i) t‖ ≤ 2 * r
      linarith only [hx, hRr])
    exact ((hV.contDiffAt (hS.mem_nhds hm)).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd := NeutralPairSeparation.displacement_of_variance hT hR hMinus hPlus.le
    (hRl.trans (by linarith only [hMinus])) hCp.le hflow htransport h1 hTop hpos hmass hc
    hμ hu hU hspeed hfield' hs hsep hvar A H hA0 hH0 hcost.1
    ((hcost.2 T ⟨hT.le, le_rfl⟩).2) hVslice
    (fun t ht i x hx => hDH t ht i x (by linarith only [hx, hRr])) hcross
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun t ht => ?_⟩
  obtain ⟨_, _, hlo, hhi, hv, hnonneg⟩ := hp.2.2.2.2 t ht
  have hgap := (hd.2.2.2.2 t ht).2
  have hηsq : η ^ 2 ≤ η₀ ^ 2 := by nlinarith only [hη.le, hηη.le, hη₀.le]
  refine ⟨(hd.2.2.2.2 t ht).1, ?_, ?_, hlo, hhi, ?_, hnonneg⟩
  · exact hgap.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; nlinarith only [mul_nonneg hCp.le hPlus.le, sq_nonneg η]) hδ.le)
  · calc
      _ ≤ C * (ellPlus + η₀ ^ 2) * δ := by gcongr
      _ ≤ C * (ellPlus + η₀ ^ 2) * δ₀ := mul_le_mul_of_nonneg_left hδδ hden.le
      _ ≤ ellMinus / 4 := hsmall
  · exact hv.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg η))

end EulerLean.Patch.LiteralNormNeutralPairSeparation
