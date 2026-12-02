import EulerLean.Patch.ReferenceVariableCoreMaterialJetBound

/-!
# Both all-order variable-core estimates with an arbitrary continuous reference

Source PDF pp.28--32, the quantitative pair of estimates in (4.5).
The literal nonself field excludes ONLY the observed core and retains
all three same-index companion patches and every other hierarchy index.
Every original carrier remains sigma(t,j)*d_j/32. Other indices' local
allowances may vary in time without continuity; only the observed stage
allowance sigmaObs is fixed on the provided original interval.

One explicit Ctotal and Ban depend ONLY on prior positive cGap, below
all local allowances. Every actual spatial derivative of order nu>=1
is joint C1 on the OPEN sigmaObs*d/2 centroid tube, spatially bounded at
EVERY CLOSED time on the CLOSED sigmaObs*d/4 receiver, and has its TRUE
actual-centroid material Jacobian bound at INTERIOR times on that SAME
quarter receiver. Both estimates therefore hold on the eighth subball.

Original SAME canonical transport and INITIAL probability data supply
current integrability, positivity and mass BEFORE the local spatial
estimate. That estimate is first proved at sigmaObs; only numerical
coefficients are then compared with cGap. The actual mixed-jet producer
and fixed isometry give the material estimate. No carrier is shrunk to
cGap*d/32, and no derivative, jet or analytic norm is an input.

This is a conditional (4.5) bridge on honestly supplied stopped geometry.
The coarse reference Z needs ONLY continuity on the provided interval;
a genuine later restart can retain its original shifted reference,
without identifying it with a new origin-zero canonical trajectory.
No endpoint material derivative, joint time-infinity, stage crossing,
common bootstrap construction or complete Lemma 4.2 is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceVariableCoreExteriorAllOrders
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem all_orders {T q L δ cGap : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap)
    (hMargin : Scales.h L/2 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (σObs : ℝ) (σ : ℝ → ℕ → ℝ)
    (hσ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, cGap ≤ σ t j)
    (hσhi : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, σ t j ≤ 1)
    (hObserved : ∀ t ∈ Icc (0 : ℝ) T, σ t k = σObs)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hCS : ∀ j ≤ N, ∀ l, HasCompactSupport (μ₀ j l))
    (hμ : ∀ j ≤ N, ∀ l, AEStronglyMeasurable (Function.uncurry (μ j l))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ k i) t ∈ Metric.closedBall
      (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      σ t j*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0)
    (hLocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (σ t j*Scales.d q L j/32) → μ j l t y=0)
 :
    let Ctotal := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban := 16/cGap
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    ∀ ν : ℕ, 1 ≤ ν →
      ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2)
        (PhysicalMovingBallGradientC1.domain T (σObs*Scales.d q L k/2) (centroid (μ k i))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (σObs*Scales.d q L k/4),
        ‖iteratedFDeriv ℝ ν (fun y => V (t,y)) x‖ ≤
          Ctotal*Ban^ν*(ν.factorial : ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1))) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (σObs*Scales.d q L k/4),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
          Ctotal*Ban^ν*((ν+2).factorial : ℝ)/
            ((Scales.tau q L k)^2*(Scales.d q L k)^(ν-1)) := by
  let Ctotal := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
  have h0 : (0 : ℝ)∈Icc (0 : ℝ) T := ⟨le_refl _,hT.le⟩
  have hσObs : cGap≤σObs := by simpa only [hObserved 0 h0] using hσ 0 h0 k hkN
  have hσObsHi : σObs≤1 := by simpa only [hObserved 0 h0] using hσhi 0 h0 k hkN
  have hσPos : 0<σObs := hc.trans_le hσObs
  have hc1 : cGap≤1 := hσObs.trans hσObsHi
  have hMargin4 : Scales.h L/4≤δ := by
    have hh := Scales.h_pos L
    linarith only [hMargin,hh]
  have hObservedMargin : Scales.h L*σObs/4≤δ := by
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσObsHi (Scales.h_pos L).le)
      (by norm_num : (0 : ℝ)≤4)).trans (by simpa only [mul_one] using hMargin4)
  have hSpatialCoefficient : 512/cGap^2≤Ctotal := by
    dsimp only [Ctotal]
    have hp : 0≤(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2 := by positivity
    linarith only [hp]
  have hMaterialCoefficient : (33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2≤Ctotal := by
    dsimp only [Ctotal]
    have hp : 0≤512/cGap^2 := by positivity
    linarith only [hp]
  have hd := Scales.d_pos q L k
  have hτ := Scales.tau_pos q L k
  dsimp only
  intro ν hν
  have hJet := ReferenceVariableCoreMaterialJetBound.material_bound hT hq hL hScale hδ hδmax hc hMargin
    hkN ε hε i Z hZ hflow hΩtr hΩ1 hΩTop μ μ₀ σObs σ hσ hσhi hObserved
    htr hInit h1 hTop hpos hmass hCS hμ hlocal hsep hcarrier hLocal (ν-1)
  rw [Nat.sub_add_cancel hν] at hJet
  refine ⟨hJet.1,?_,?_⟩
  · intro t ht x hx
    have hcur1 (j : ℕ) (hj : j≤N) (l : Fin 4) : MemLp (μ j l t) 1 volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t ht).1
    have hProb (j : ℕ) (hj : j≤N) (l : Fin 4) :=
      ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
        (htr j hj l t ht) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
    have hMass (j : ℕ) (hj : j≤N) (l : Fin 4) : (∫ y : Plane, μ j l t y)=1 :=
      (hProb j hj l).2.2.trans (hmass j hj l)
    have hSep : ∀ j∈Finset.univ.erase i,
        σObs*Scales.d q L k≤‖centroid (μ k i) t-centroid (μ k j) t‖ := by
      simpa only [hObserved t ht] using hsep t ht k hkN i
    have hComp (j : Fin 4) (_hj : j∈Finset.univ.erase i) :
        ∀ᵐ y ∂(volume : Measure Plane),
          y∉Metric.closedBall (centroid (μ k j) t) (σObs*Scales.d q L k/32) → μ k j t y=0 := by
      simpa only [hObserved t ht] using hLocal t ht k hkN j
    have hSpatial := NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax
      hσPos hσObsHi hObservedMargin hkN ε hε (fun j l => μ j l t)
      (fun l => centroid (μ k l) t) i (Z t)
      (fun j hj l => memLp_one_iff_integrable.mp (hcur1 j hj l))
      (fun j hj l => (hProb j hj l).2.1) hMass (hcarrier t ht) (hlocal t ht)
      hSep hComp le_rfl x hx
    have hCoefficient : 512/σObs^2≤Ctotal :=
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le hσObs 2)).trans hSpatialCoefficient
    have hBan : 16/σObs≤16/cGap := div_le_div_of_nonneg_left (by norm_num) hc hσObs
    apply (hSpatial.2.2 ν hν).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hCoefficient (pow_le_pow_left₀ (by positivity) hBan ν)
        (by positivity) (by positivity)) (by positivity)
  · intro t ht x hx
    apply (hJet.2 t ht x hx).trans
    have hPow : (16/cGap)^(ν-1)≤(16/cGap)^ν :=
      pow_le_pow_right₀ ((le_div_iff₀ hc).mpr (by linarith only [hc1]) : (1 : ℝ)≤16/cGap)
        (by omega)
    have hFac : (((ν-1)+2).factorial : ℝ)≤((ν+2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show ν-1+2≤ν+2 by omega)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul
      (mul_le_mul hMaterialCoefficient hPow (by positivity) (by positivity)) hFac
      (by positivity) (by positivity)

end EulerLean.Patch.ReferenceVariableCoreExteriorAllOrders
