import EulerLean.Patch.NonselfMaterialJetBound

/-!
# The genuine source-order nonself material derivative

Source PDF pp.30--32, the material estimate in (4.5), with every integer
nu >= 1 explicit. The ORIGINAL finite nonself field retains all remote
patches and all three companions, and the direction is the ACTUAL raw
centroid derivative at the original physical time. Initial transport and
current stopped geometry derive all input regularity and material rows.

The actual spatial D^nu V is jointly C1 on the OPEN cstar*d/4 tube.
Its true joint Jacobian in direction (1,centroid') obeys the physical
Ban^nu (nu+2)!/(tau^2*d^(nu-1)) estimate on the SAME CLOSED cstar*d/8
ball as the proved producer. Only the order is reindexed: there is no
radius enlargement, new graph, prescribed jet or higher time regularity.
The domain and stopped geometry remain explicit, so this corollary does
not assert the full source (4.5) or construct the stopped regime.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialSourceOrder
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem source_order_bound {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (ν : ℕ) (hν : 1 ≤ ν) :
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun x => V (p.1,x)) p.2)
      (PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/4) (centroid (μ k i))) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/8),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
          ((33554432/cstar^4)+(131072/cstar^4)*(16/cstar)^2)*
            (16/cstar)^ν*((ν+2).factorial : ℝ)/
              ((Scales.tau q L k)^2*(Scales.d q L k)^(ν-1)) := by
  have hh := NonselfMaterialJetBound.material_bound hT hq hL hScale hδ hδmax hc hc1 hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hlocal hsep hcarrier hLocal (ν-1)
  have hOrder : ν-1+1=ν := Nat.sub_add_cancel hν
  rw [hOrder] at hh
  refine ⟨hh.1,?_⟩
  intro t ht x hx
  apply (hh.2 t ht x hx).trans
  have hPow : (16/cstar)^(ν-1) ≤ (16/cstar)^ν :=
    pow_le_pow_right₀ ((le_div_iff₀ hc).mpr (by linarith only [hc1]) : (1:ℝ) ≤ 16/cstar)
      (by omega)
  have hFac : (((ν-1)+2).factorial : ℝ) ≤ ((ν+2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show ν-1+2 ≤ ν+2 by omega)
  have hd := Scales.d_pos q L k
  have hτ := Scales.tau_pos q L k
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hFac
    (by positivity) (by positivity)

end EulerLean.Patch.NonselfMaterialSourceOrder
