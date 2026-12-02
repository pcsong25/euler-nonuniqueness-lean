import EulerLean.Patch.NonselfMaterialWideJetBound

/-!
# Actual all-order exterior bounds on the source concentric balls

Source PDF pp.30--32, the two quantitative estimates displayed in (4.5).
The literal nonself V excludes ONLY the observed core and includes every
remote patch and all three companions with the original Gamma/sign.
For every integer nu >= 1, its actual D^nu spatial jet is jointly C1
on the OPEN cstar*d/2 centroid tube. The original spatial derivative is
bounded at EVERY CLOSED time on the CLOSED cstar*d/4 ball; its true joint
Jacobian along the ACTUAL centroid velocity is bounded at INTERIOR times
on that SAME closed quarter ball. In particular both estimates apply on
the smaller concentric closed eighth ball without changing constants.

Initial one/top/probability data, the original canonical RLF and SAME
exact transports derive all current certificates before the spatial
estimate. The genuine mixed-jet producer and fixed currying isometry
supply the material estimate; no jet or norm bound is assumed. The
explicit Ctotal and Ban depend only on the fixed separation cstar,
never on the order, cutoff, index, duration, phase or history.

Honest current stopped geometry and a single large-L margin remain
inputs. No endpoint material jet, joint time infinity, complete stopped
regime, finite instability or exact main completion is asserted.
-/

noncomputable section
namespace EulerLean.Patch.NonselfExteriorAllOrders
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem all_orders {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/2 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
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
      y ∉ Metric.closedBall (centroid (μ j l) t) (cstar*Scales.d q L j/32) → μ j l t y=0) :
    let Ctotal := (512/cstar^2)+(33554432/cstar^4)+(1179648/cstar^4)*(16/cstar)^2
    let Ban := 16/cstar
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    ∀ ν : ℕ, 1 ≤ ν →
      ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2)
        (PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/2) (centroid (μ k i))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/4),
        ‖iteratedFDeriv ℝ ν (fun y => V (t,y)) x‖ ≤
          Ctotal*Ban^ν*(ν.factorial : ℝ)/(Scales.tau q L k*(Scales.d q L k)^(ν-1))) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/4),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
          Ctotal*Ban^ν*((ν+2).factorial : ℝ)/
            ((Scales.tau q L k)^2*(Scales.d q L k)^(ν-1)) := by
  let Ctotal := (512/cstar^2)+(33554432/cstar^4)+(1179648/cstar^4)*(16/cstar)^2
  have hMargin4 : Scales.h L*cstar/4 ≤ δ := by
    have hhc := mul_pos (Scales.h_pos L) hc
    linarith only [hMargin,hhc]
  have hSpatialCoefficient : 512/cstar^2 ≤ Ctotal := by
    dsimp only [Ctotal]
    have hp : 0 ≤ (33554432/cstar^4)+(1179648/cstar^4)*(16/cstar)^2 := by positivity
    linarith only [hp]
  have hMaterialCoefficient : (33554432/cstar^4)+(1179648/cstar^4)*(16/cstar)^2 ≤ Ctotal := by
    dsimp only [Ctotal]
    have hp : 0 ≤ 512/cstar^2 := by positivity
    linarith only [hp]
  have hd := Scales.d_pos q L k
  have hτ := Scales.tau_pos q L k
  dsimp only
  intro ν hν
  have hh := NonselfMaterialWideJetBound.material_bound hT hq hL hScale hδ hδmax hc hc1 hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hlocal hsep hcarrier hLocal (ν-1)
  rw [Nat.sub_add_cancel hν] at hh
  refine ⟨hh.1,?_,?_⟩
  · intro t ht x hx
    have hcur1 (j : ℕ) (hj : j ≤ N) (l : Fin 4) : MemLp (μ j l t) 1 volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t ht).1
    have hProb (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
      ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
        (htr j hj l t ht) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
    have hMass (j : ℕ) (hj : j ≤ N) (l : Fin 4) : (∫ y : Plane, μ j l t y)=1 :=
      (hProb j hj l).2.2.trans (hmass j hj l)
    have hSpatial := NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax hc hc1 hMargin4
      hkN ε hε (fun j l => μ j l t) (fun l => centroid (μ k l) t) i
      (TransportedCanonicalReference.reference T Ω t)
      (fun j hj l => memLp_one_iff_integrable.mp (hcur1 j hj l))
      (fun j hj l => (hProb j hj l).2.1) hMass (hcarrier t ht) (hlocal t ht)
      (hsep t ht k hkN i) (fun j _ => hLocal t ht k hkN j) le_rfl x hx
    apply (hSpatial.2.2 ν hν).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSpatialCoefficient (by positivity)) (by positivity)
  · intro t ht x hx
    apply (hh.2 t ht x hx).trans
    have hPow : (16/cstar)^(ν-1) ≤ (16/cstar)^ν :=
      pow_le_pow_right₀ ((le_div_iff₀ hc).mpr (by linarith only [hc1]) : (1:ℝ) ≤ 16/cstar)
        (by omega)
    have hFac : (((ν-1)+2).factorial : ℝ) ≤ ((ν+2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show ν-1+2 ≤ ν+2 by omega)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul
      (mul_le_mul hMaterialCoefficient hPow (by positivity) (by positivity)) hFac
      (by positivity) (by positivity)

end EulerLean.Patch.NonselfExteriorAllOrders
