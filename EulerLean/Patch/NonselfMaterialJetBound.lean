import EulerLean.Patch.NonselfActualCentroidMaterialBound
import EulerLean.Patch.NonselfGradientMixedDerivatives
import EulerLean.Foundation.MaterialJetUncurrying

/-!
# Genuine allorder material bounds for the ORIGINAL nonself velocity

Source PDF pp.30--32, the material half of (4.5) on the actual smaller
closed cstar*d/8 receiving ball. The original nonself field retains every
remote and all three companion canonical patches. Its actual spatial
(m+1)-jet is jointly C1 on the larger OPEN cstar*d/4 centroid tube, and
its TRUE joint Jacobian at the ACTUAL centroid direction obeys the
physical tau^-2*d^-m estimate. No derivative or jet bound is an input.

Initial certificates and SAMEcanonicaltransport/currentstoppedgeometry
feed the proved actual spatial-input producer; ONElocalcylinder before
ALLorders derives every necessary genuine spatial/mixed derivative.
Original signed material-row integrability precedes the material identity.
Exact finite reindexing identifies its rate with the actual-centroid
integral, and FIXEDcurrying isometry transfers to TRUE D^(m+1)V with
EXACTnorm equality. All constants precede arbitrary m,k,N and duration.

No endpoint jet, jointtime infinity, larger closed-ball material bound,
fullstopped-regime construction or exactmain completion is asserted.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialJetBound
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem rate_eq (q L : ℝ) {N k : ℕ} (hkN : k ≤ N) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ) (i : Fin 4) (t : ℝ) :
    NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t =
      fun x => PhysicalHierarchyGradientC1.materialRate q L N k ε μ Ω (t,x)
          (deriv (centroid (μ k i)) t)+
        CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L k) ε (μ k) Ω i (t,x)
          (deriv (centroid (μ k i)) t) := by
  funext x
  dsimp only [NonselfActualCentroidMaterialBound.field,NonselfMaterialCentroidAlgebra.field]
  rw [NonselfMaterialCentroidIndexing.sum_indices hkN i (fun j l =>
    ExteriorMaterialAnalytic.field (fun y => (Scales.Gamma q L j*ε l)*μ j l t y)
      (deriv (centroid (μ k i)) t) (canonicalVelocity (Ω t)) x)]
  rfl
theorem material_bound {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (m : ℕ) :
    let V : ℝ × Plane → Plane := fun p =>
      HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l p.1) p.2
    ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ (m+1) (fun x => V (p.1,x)) p.2)
      (PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/4) (centroid (μ k i))) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/8),
        ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ (m+1) (fun y => V (p.1,y)) p.2)
            (t,x) (1,deriv (centroid (μ k i)) t)‖ ≤
          ((33554432/cstar^4)+(131072/cstar^4)*(16/cstar)^2)*
            (16/cstar)^m*((m+2).factorial : ℝ)/
              ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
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
  have hJet := NonselfGradientMixedDerivatives.c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp m
  have hOpen := (TransportedNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp).1
  refine ⟨MaterialJetUncurrying.contDiffOn_jet V m hJet.1,?_⟩
  intro t ht x hx
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hp : (t,x) ∈ PhysicalMovingBallGradientC1.domain T (cstar*Scales.d q L k/4) (centroid (μ k i)) := by
    refine ⟨ht,Metric.mem_ball.mpr ?_⟩
    have hh := Metric.mem_closedBall.mp hx
    linarith only [hh,hcd]
  have hDiff := (hJet.1.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num)
  have hMat := (hJet.2 (t,x) hp (deriv (centroid (μ k i)) t)).2.2
  have hNorm := NonselfActualCentroidMaterialBound.all_orders hT hq hL hScale hδ hδmax hc hc1 hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS k hkN i)
    (hμ k hkN i) t ht (TransportedCanonicalReference.reference T Ω t) (hcarrier t htC)
    (hlocal t htC) (hsep t htC) (hLocal t htC) x hx m
  calc
    _ = ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ m
          (fderiv ℝ (fun y => V (p.1,y))) p.2) (t,x) (1,deriv (centroid (μ k i)) t)‖ :=
      MaterialJetUncurrying.norm_materialJacobian_eq V m (t,x) hDiff _
    _ = ‖iteratedFDeriv ℝ m (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x‖ := by
      exact congrArg norm (hMat.trans (congrArg
        (fun F : Plane → (Plane →L[ℝ] Plane) => iteratedFDeriv ℝ m F x)
        (rate_eq q L hkN ε μ Ω i t).symm))
    _ ≤ _ := hNorm.2.2
end EulerLean.Patch.NonselfMaterialJetBound
