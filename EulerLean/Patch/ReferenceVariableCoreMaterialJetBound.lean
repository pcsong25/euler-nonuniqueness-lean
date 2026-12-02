import EulerLean.Patch.NonselfMaterialJetBound
import EulerLean.Patch.VariableCoreMaterialWideBall
import EulerLean.Patch.ReferenceNonselfMixedDerivatives

/-!
# Actual variable-core material jets with an arbitrary continuous reference

Source PDF pp.28--32, the mixed-stage receiving balls in (4.5).
Other configurations may change their local allowance sigma(t,j); no
continuity of these geometric labels is required. Only the observed
stage allowance sigmaObs is fixed on the provided interval, through the
honest equality sigma(t,k)=sigmaObs. All actual cores remain
sigma(t,j)*d_j/32. The genuine mixed-derivative producer is applied with
independent receiving radius sigmaObs*d_k/2, source-core radius
sigmaObs*d_k/32 and separation sigmaObs*d_k. No core is shrunk to cGap.
The single margin h/2<=delta gives receiver containment for ALL indices.

The actual spatial (m+1)-jet of the literal full nonself velocity is
joint C1 on the OPEN actual half-core tube. Its TRUE joint derivative
along the ORIGINAL centroid direction obeys a uniform bound on the
CLOSED actual quarter-core receiver. Actual signed-row integrability
and the material-integral identity precede the fixed currying-isometry
norm transfer. Constants depend only on the prior positive cGap below
every sigma(t,j), before all orders, cutoffs and original histories.

Honest original transport and current stopped geometry remain inputs.
No endpoint material jet, joint time infinity, stage transition, phase
choice or common stopped-regime construction is asserted. The arbitrary
coarse reference Z is ONLY closed-continuous geometric data, so a genuine
later restart may retain its original shifted reference. No reference
ODE, derivative, coordinate translation or restarted history is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceVariableCoreMaterialJetBound
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem material_bound {T q L δ cGap : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (m : ℕ) :
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ (m+1) (fun x => V (p.1,x)) p.2)
      (PhysicalMovingBallGradientC1.domain T (σObs*Scales.d q L k/2) (centroid (μ k i))) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (σObs*Scales.d q L k/4),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ (m+1) (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
          ((33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*
            (16/cGap)^m*((m+2).factorial : ℝ)/
              ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
  let V : ℝ × Plane → Plane := fun p =>
    HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl _,hT.le⟩
  have hσObs : cGap ≤ σObs := by simpa only [hObserved 0 h0] using hσ 0 h0 k hkN
  have hσObsHi : σObs ≤ 1 := by simpa only [hObserved 0 h0] using hσhi 0 h0 k hkN
  have hσk : 0 < σObs := hc.trans_le hσObs
  have hcd : 0 < σObs*Scales.d q L k := mul_pos hσk (Scales.d_pos q L k)
  have hmargin : σObs*Scales.d q L k/2+σObs*Scales.d q L k/32 < σObs*Scales.d q L k := by
    linarith only [hcd]
  have hMargin4 : Scales.h L/4 ≤ δ := by
    have hh := Scales.h_pos L
    linarith only [hMargin,hh]
  have hLocalMargin : Scales.h L*σObs/2 ≤ δ := by
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσObsHi (Scales.h_pos L).le)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (by simpa only [mul_one] using hMargin)
  have hRadius : σObs*Scales.d q L k/2 ≤ δ*Scales.R L k := by
    have hh := NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le (by positivity : 0 ≤ 2*σObs)
      (show Scales.h L*(2*σObs)/4 ≤ δ from by nlinarith only [hLocalMargin]) k
    convert! hh using 1
    ring
  have hOne (j : ℕ) (hj : j ≤ N) (l : Fin 4) := memLp_one_iff_integrable.mp (h1 j hj l)
  have hComp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (l : Fin 4) (_hl : l ∈ Finset.univ.erase i) :
      ∀ᵐ y ∂(volume : Measure Plane),
        y ∉ Metric.closedBall (centroid (μ k l) t) (σObs*Scales.d q L k/32) → μ k l t y=0 := by
    simpa only [hObserved t ht] using hLocal t ht k hkN l
  have hSep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ∀ j ∈ Finset.univ.erase i,
      σObs*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖ := by
    simpa only [hObserved t ht] using hsep t ht k hkN i
  have hJet := ReferenceNonselfMixedDerivatives.c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp m
  have hOpen := (ReferenceNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp).1
  refine ⟨MaterialJetUncurrying.contDiffOn_jet V m hJet.1,?_⟩
  intro t ht x hx
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hp : (t,x) ∈ PhysicalMovingBallGradientC1.domain T (σObs*Scales.d q L k/2) (centroid (μ k i)) := by
    refine ⟨ht,Metric.mem_ball.mpr ?_⟩
    have hh := Metric.mem_closedBall.mp hx
    linarith only [hh,hcd]
  have hDiff := (hJet.1.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num)
  have hMat := (hJet.2 (t,x) hp (deriv (centroid (μ k i)) t)).2.2
  have hxCurrent : x ∈ Metric.closedBall (centroid (μ k i) t) (σ t k*Scales.d q L k/4) := by
    simpa only [hObserved t htC] using hx
  have hNorm := VariableCoreMaterialWideBall.all_orders hT hq hL hScale hδ hδmax hc hMargin4
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ (σ t) (hσ t htC) (hσhi t htC) htr hInit h1 hTop hpos hmass (hCS k hkN i)
    (hμ k hkN i) t ht (Z t) (hcarrier t htC)
    (hlocal t htC) (hsep t htC) (hLocal t htC) x hxCurrent m
  calc
    _ = ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ m
          (fderiv ℝ (fun y => V (p.1,y))) p.2) (t,x) (1,deriv (centroid (μ k i)) t)‖ :=
      MaterialJetUncurrying.norm_materialJacobian_eq V m (t,x) hDiff _
    _ = ‖iteratedFDeriv ℝ m (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x‖ := by
      exact congrArg norm (hMat.trans (congrArg
        (fun F : Plane → (Plane →L[ℝ] Plane) => iteratedFDeriv ℝ m F x)
        (NonselfMaterialJetBound.rate_eq q L hkN ε μ Ω i t).symm))
    _ ≤ _ := hNorm.2.2
end EulerLean.Patch.ReferenceVariableCoreMaterialJetBound
