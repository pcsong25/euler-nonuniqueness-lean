import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.HierarchyCentroidAverage
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Euler.ActiveTransportTransfer

/-!
# The actual hierarchy centroid direction and its derived Taylor error

Source PDF pp.32,75, (4.5)/(7.1). The SAME original canonical RLF and
INITIAL signed total partition derive the actual current canonical
velocity identity. Initial tag norms/probability derive all current
certificates. Genuine centroid transport+C0 gives EVERY-interior actual
derivative; the proved singular self average is zero AFTER integrability.
The actual nonself Hessian is derived from the finite canonical fields
and honest current gaps/carriers, before its quadratic Taylor estimate.
No current velocity decomposition, centroid ODE/jet, Hessian/norm bound,
desired Taylor error or common datum across finite histories is assumed.
The resulting actual centroid direction is fixed in SPACE when supplied
to a material-gradient theorem; no time derivative of that direction or
higher temporal regularity is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.TransportedHierarchyCentroid
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem centroid_nonself_at {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ∈ Finset.univ.erase i,
      cstar*Scales.d q L k ≤ ‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hLocal : ∀ j : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ k j) t) (cstar*Scales.d q L k/32) → μ k j t y=0) :
    ContDiffOn ℝ 1 (centroid (μ k i)) (Ioo 0 T) ∧
      Integrable (fun x : Plane => μ k i t x • canonicalVelocity (μ k i t) x) volume ∧
      (∫ x : Plane, μ k i t x • canonicalVelocity (μ k i t) x)=0 ∧
      Integrable (fun x : Plane => μ k i t x •
        HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) x) volume ∧
      HasDerivAt (centroid (μ k i))
        (∫ x : Plane, μ k i t x • HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) x) t ∧
      deriv (centroid (μ k i)) t=
        (∫ x : Plane, μ k i t x • HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) x) ∧
      Integrable (fun x : Plane => μ k i t x * ‖x-centroid (μ k i) t‖^2) volume ∧
      ‖deriv (centroid (μ k i)) t-
          HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t) (centroid (μ k i) t)‖ ≤
        (HierarchyCentroidAverage.hessianConstant cstar/(Scales.tau q L k*Scales.d q L k))*
          ∫ x : Plane, μ k i t x * ‖x-centroid (μ k i) t‖^2 := by
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hcur1 (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t htC).1
  have hcurTop (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (hTop j hj l) t htC).1
  have hProb (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj l t htC) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hcurMass (j : ℕ) (hj : j ≤ N) (l : Fin 4) : (∫ y : Plane, μ j l t y)=1 :=
    (hProb j hj l).2.2.trans (hmass j hj l)
  have hCentroid := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr k hkN i)
    (memLp_one_iff_integrable.mp (h1 k hkN i)) hsupp hμ
  have hSelf := HierarchyCentroidAverage.self_free_mean q L hkN ε (fun j l => μ j l t) i hcur1 hcurTop
  have hPoint := HierarchyCentroidAverage.point_error hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε
    (fun j l => μ j l t) i Z (fun j hj l => memLp_one_iff_integrable.mp (hcur1 j hj l))
    (hcurTop k hkN i) (fun j hj l => (hProb j hj l).2.1) hcurMass hcarrier hbi hsep hLocal
  have hCanonical : canonicalVelocity (Ω t)=
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun j l => μ j l t)) := by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t htC x).2.2.2.1
  have hd := hCentroid.2.2.2.1 t ht
  rw [hCanonical,hSelf.2.2.2.2] at hd
  refine ⟨hCentroid.2.2.2.2,hSelf.1,hSelf.2.1,hSelf.2.2.2.1,hd,hd.deriv,hPoint.2.1,?_⟩
  rw [hd.deriv]
  exact hPoint.2.2

end EulerLean.Patch.TransportedHierarchyCentroid
