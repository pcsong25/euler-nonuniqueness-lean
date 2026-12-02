import EulerLean.Patch.ReferenceVariableCoreExteriorAllOrders
import EulerLean.Patch.RestartedCanonicalTagData

/-!
# Actual later-interval all-order nonself estimates

Source PDF pp.23--24 and28--32. The original physical interval is
restricted and genuinely restarted at t0 on the SAME maps. Initial
compact representatives at t0 are explicit indicators of the actual
endpoint coarse balls, not assumed pointwise compact support of a
chosen current density representative. Current norms, probability,
partition, exact transport and shifted joint ASM are all derived.

Only the actual geometry on [t0,t0+S] is used. The original continuous
reference Z(t0+s) and the current local allowances sigma(t0+s,j) are
retained; only the observed stage allowance is fixed on this interval.
No new origin-zero reference, disk initial datum, concentration restart,
elapsed-age reset or stage choice is made. All quantitative constants
are the existing functions of fixed cGap only. The material direction
is the actual derivative of the explicitly SHIFTED raw centroid, only
at interior shifted times; no original endpoint jet is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.RestartedVariableCoreExteriorAllOrders
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem all_orders {H t0 S q L δ cGap : ℝ}
    (ht0 : 0 ≤ t0) (hS : 0 < S) (hEnd : t0+S ≤ H) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap)
    (hMargin : Scales.h L/2 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc t0 (t0+S)))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn H Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (σObs : ℝ) (σ : ℝ → ℕ → ℝ)
    (hσ : ∀ t ∈ Icc t0 (t0+S), ∀ j ≤ N, cGap ≤ σ t j)
    (hσhi : ∀ t ∈ Icc t0 (t0+S), ∀ j ≤ N, σ t j ≤ 1)
    (hObserved : ∀ t ∈ Icc t0 (t0+S), σ t k = σObs)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn H (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hμ : ∀ j ≤ N, ∀ l, AEStronglyMeasurable (Function.uncurry (μ j l))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc t0 (t0+S), centroid (μ k i) t ∈ Metric.closedBall
      (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ t ∈ Icc t0 (t0+S), ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      σ t j*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hcarrier : ∀ t ∈ Icc t0 (t0+S), ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0)
    (hLocal : ∀ t ∈ Icc t0 (t0+S), ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (σ t j*Scales.d q L j/32) → μ j l t y=0)
 :
    let μs : ℕ → Fin 4 → ℝ → Plane → ℝ := fun j l s => μ j l (t0+s)
    let Ctotal := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban := 16/cGap
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μs j l p.1) p.2
    ∀ ν : ℕ, 1 ≤ ν →
      ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2)
        (PhysicalMovingBallGradientC1.domain S (σObs*Scales.d q L k/2) (centroid (μs k i))) ∧
      (∀ t ∈ Icc (0 : ℝ) S, ∀ x ∈ Metric.closedBall (centroid (μs k i) t) (σObs*Scales.d q L k/4),
        ‖iteratedFDeriv ℝ ν (fun y => V (t,y)) x‖ ≤
          Ctotal*Ban^ν*(ν.factorial : ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1))) ∧
      ∀ t ∈ Ioo (0 : ℝ) S, ∀ x ∈ Metric.closedBall (centroid (μs k i) t) (σObs*Scales.d q L k/4),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μs k i)) t)‖ ≤
          Ctotal*Ban^ν*((ν+2).factorial : ℝ)/
            ((Scales.tau q L k)^2*(Scales.d q L k)^(ν-1)) := by
  let μs : ℕ → Fin 4 → ℝ → Plane → ℝ := fun j l s => μ j l (t0+s)
  let K (j : ℕ) := Metric.closedBall (Z t0+(Scales.R L j : Plane)) (δ*Scales.R L j)
  let ν₀ (j : ℕ) (l : Fin 4) := SourceInitialRearrangement.compactRepresentative (K j) (μ j l t0)
  have htStage : t0 ∈ Icc t0 (t0+S) := ⟨le_refl _,by linarith only [hS]⟩
  have htOriginal : t0 ∈ Icc (0 : ℝ) H := ⟨ht0,by linarith only [hEnd,hS]⟩
  have hStage (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) : t0+s ∈ Icc t0 (t0+S) := by
    constructor <;> linarith only [hs.1,hs.2]
  have hProps (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    RestartedCanonicalTagData.properties ht0 hS.le hEnd hflow hΩtr hΩ1 hΩTop
      (htr j hj l) (h1 j hj l) (hTop j hj l) (hμ j hj l)
      (isCompact_closedBall (Z t0+(Scales.R L j : Plane)) (δ*Scales.R L j))
      (hcarrier t0 htStage j hj l)
  obtain ⟨hFlowS,hΩtrS,hΩ1S,hΩTopS,_,_,_,_,_,_⟩ := hProps k hkN i
  have hData (j : ℕ) (hj : j ≤ N) (l : Fin 4) :
      Flow.ExactTransportOn S (μs j l) (ν₀ j l) (Flow.RestartedIntervalFlow.forward t0 X Y) ∧
      ν₀ j l =ᵐ[volume] μ j l t0 ∧ MemLp (ν₀ j l) 1 volume ∧ MemLp (ν₀ j l) ⊤ volume ∧
      HasCompactSupport (ν₀ j l) ∧ AEStronglyMeasurable (Function.uncurry (μs j l))
        (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)) := by
    obtain ⟨_,_,_,_,ht,he,h1r,hTr,hCr,hMr⟩ := hProps j hj l
    exact ⟨ht,he,h1r,hTr,hCr,hMr⟩
  have hProb (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t0 htOriginal)
      (htr j hj l t0 htOriginal) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hPosS (j : ℕ) (hj : j ≤ N) (l : Fin 4) : ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν₀ j l y := by
    filter_upwards [(hData j hj l).2.1,(hProb j hj l).2.1] with y he hp
    rw [he]
    exact hp
  have hMassS (j : ℕ) (hj : j ≤ N) (l : Fin 4) : (∫ y : Plane, ν₀ j l y)=1 :=
    (integral_congr_ae (hData j hj l).2.1).trans ((hProb j hj l).2.2.trans (hmass j hj l))
  have hCurrent := TransportedHierarchyIdentification.density_ae_eq_at q L N ε hflow hΩtr
    μ μ₀ htr hInit t0 htOriginal
  have hFamily : ∀ᵐ y ∂(volume : Measure Plane), ∀ j ∈ Finset.range (N+1), ∀ l : Fin 4,
      μ j l t0 y=ν₀ j l y :=
    (eventually_all_finset (Finset.range (N+1))).mpr (fun j hj => eventually_all.mpr
      (fun l => (hData j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l).2.1.symm))
  have hInitS : Ω t0 =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε ν₀ := by
    filter_upwards [hCurrent,hFamily] with y hy hf
    apply hy.trans
    dsimp only [HierarchyVelocitySplitting.density]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l _
    rw [hf j hj l]
  have hZS : ContinuousOn (fun s => Z (t0+s)) (Icc (0 : ℝ) S) :=
    hZ.comp (continuous_const.add continuous_id).continuousOn hStage
  exact ReferenceVariableCoreExteriorAllOrders.all_orders hS hq hL hScale hδ hδmax hc hMargin
    hkN ε hε i (fun s => Z (t0+s)) hZS hFlowS hΩtrS hΩ1S hΩTopS μs ν₀
    σObs (fun s j => σ (t0+s) j) (fun s hs => hσ (t0+s) (hStage s hs))
    (fun s hs => hσhi (t0+s) (hStage s hs)) (fun s hs => hObserved (t0+s) (hStage s hs))
    (fun j hj l => (hData j hj l).1) hInitS (fun j hj l => (hData j hj l).2.2.1)
    (fun j hj l => (hData j hj l).2.2.2.1) hPosS hMassS
    (fun j hj l => (hData j hj l).2.2.2.2.1) (fun j hj l => (hData j hj l).2.2.2.2.2)
    (fun s hs => hlocal (t0+s) (hStage s hs)) (fun s hs => hsep (t0+s) (hStage s hs))
    (fun s hs => hcarrier (t0+s) (hStage s hs)) (fun s hs => hLocal (t0+s) (hStage s hs))

end EulerLean.Patch.RestartedVariableCoreExteriorAllOrders
