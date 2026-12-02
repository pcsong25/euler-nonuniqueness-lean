import EulerLean.Patch.NonselfMaterialJetBound
import EulerLean.Patch.MaterialStreamHessian

/-!
# The actual full nonself material Jacobian on the centroid tube

Source PDF pp.30--32, the zero-order material-gradient estimate in (4.5),
and the genuine B input of the local material-stream Hessian estimate.
The original nonself velocity keeps every remote tag and all three
same-index companions, with the original signs and physical clock.

Initial data and SAME canonical transport derive joint C1 of the ACTUAL
spatial Jacobian. Genuine signed material-row integrability precedes
its joint derivative identity. The proved all-order integral estimate
at order zero then bounds that original continuous linear operator,
with no multilinear proxy or norm loss. The centroid direction is the
actual derivative of the original raw centroid, frozen in SPACE at the
queried time. Current stopped geometry remains an honest hypothesis.
No assigned derivative, material bound, relative-speed certificate,
endpoint jet, joint time infinity or stopped-regime producer is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialJacobianBound
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open scoped Topology

theorem properties {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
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
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      cstar*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0)
    (hLocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (cstar*Scales.d q L j/32) → μ j l t y=0)
    :
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    let S := PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/4) (centroid (μ k i))
    IsOpen S ∧ ContDiffOn ℝ 1 (spatialJacobian V) S ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/8),
        ‖materialJacobian V (deriv (centroid (μ k i)) t) (t,x)‖ ≤
          ((33554432/cstar^4)+(131072/cstar^4)*(16/cstar)^2)*2/(Scales.tau q L k)^2 := by
  let V : ℝ × Plane → Plane := fun p =>
    HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
  have hcd : 0 < cstar*Scales.d q L k := mul_pos hc (Scales.d_pos q L k)
  have hmargin : cstar*Scales.d q L k/4+cstar*Scales.d q L k/32 < cstar*Scales.d q L k := by
    linarith only [hcd]
  have hRadius := NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hOne (j : ℕ) (hj : j ≤ N) (l : Fin 4) := memLp_one_iff_integrable.mp (h1 j hj l)
  have hComp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (l : Fin 4) (_hl : l ∈ Finset.univ.erase i) :=
    hLocal t ht k hkN l
  have hSep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := hsep t ht k hkN i
  have hActual := TransportedNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp
  refine ⟨hActual.1,hActual.2.1,?_⟩
  intro t ht x hx
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hp : (t,x) ∈ PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/4) (centroid (μ k i)) := by
    refine ⟨ht,Metric.mem_ball.mpr ?_⟩
    have hh := Metric.mem_closedBall.mp hx
    linarith only [hh,hcd]
  have hRows := hActual.2.2 (t,x) hp (deriv (centroid (μ k i)) t)
  have hEq : materialJacobian V (deriv (centroid (μ k i)) t) (t,x)=
      NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t x := by
    exact hRows.2.2.trans (congrFun (NonselfMaterialJetBound.rate_eq q L hkN ε μ Ω i t).symm x)
  have hNorm := NonselfActualCentroidMaterialBound.all_orders hT hq hL hScale hδ hδmax hc hc1 hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS k hkN i)
    (hμ k hkN i) t ht (TransportedCanonicalReference.reference T Ω t) (hcarrier t htC)
    (hlocal t htC) (hsep t htC) (hLocal t htC) x hx 0
  rw [hEq]
  simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one,Nat.reduceAdd,
    show ((0+2).factorial : ℝ)=2 by norm_num] using hNorm.2.2

end EulerLean.Patch.NonselfMaterialJacobianBound
