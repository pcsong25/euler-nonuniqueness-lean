import EulerLean.Patch.PhysicalHierarchyGradientC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.HierarchyMaterialFiniteRate
import EulerLean.Euler.ActiveTransportTransfer

/-!
# The actual physical finite material Jacobian has the sharp hierarchy bound

Source PDF pp.30--32, (4.3). The SAME original canonical RLF transports
the total and every signed tag. Its INITIAL signed partition and genuine
initial L1/top probability certificates derive the current canonical
density identity and all current certificates used by the finite bound.
Original signed rows are integrable BEFORE canonical congruence. The
actual every-point physical Jacobian in the actual frozen point-field
direction equals the literal finite material rate and has its proved
cutoff-independent bound. No current decomposition, material derivative,
relative-speed/norm oracle or relation between different initial finite
histories is an input. All derivative assertions concern Ioo ONLY.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyMaterialBound
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem material_jacobian_bound {T q L δ c : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hsep : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1)
    {n N : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hsupp : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (p : ℝ × Plane) (hp : p ∈ PhysicalCanonicalGradientC1.domain T L δ n Z)
    (b : Fin 4 → Plane) (P : Finset (Fin 4)) (i : Fin 4)
    (hbi : b i ∈ Metric.closedBall (Z p.1+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (hpoint : ∀ j ∈ P.erase i, c*Scales.d q L n ≤ ‖b i-b j‖)
    (hpatch : ∀ j ∈ Finset.univ\P, ∀ᵐ y ∂(volume : Measure Plane),
      μ n j p.1 y ≠ 0 → c*Scales.d q L n ≤ ‖b i-y‖)
    (hsame : ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l p.1 y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j p.1 z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j,
      Integrable (ExteriorMaterialRate.materialDensity
        (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2
        (FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j p.1) b P i)
        (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) p
        (1,FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j p.1) b P i) =
          HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j p.1) b P i p.2 ∧
      ‖fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) p
        (1,FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j p.1) b P i)‖ ≤
          (131072/c)*Scales.h L^(2*Scales.beta q-1) := by
  have ht : p.1 ∈ Icc (0 : ℝ) T := ⟨hp.1.1.le,hp.1.2.le⟩
  have hInitialI (k : ℕ) (hk : k ≤ N) (j : Fin 4) : Integrable (μ₀ k j) volume :=
    memLp_one_iff_integrable.mp (h1 k hk j)
  have hActual := (PhysicalHierarchyGradientC1.gradient_c1_material hT hL hδ hδmax q N n ε
    hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInitialI hsupp hμ hcarrier).2.2 p hp
      (FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j p.1) b P i)
  have hcur1 (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) p.1 ht).1
  have hcurTop (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (hTop k hk j) p.1 ht).1
  have hProb (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at p.1 ht)
      (htr k hk j p.1 ht) (hInitialI k hk j) (hpos k hk j)
  have hcurMass (k : ℕ) (hk : k ≤ N) (j : Fin 4) : (∫ y : Plane, μ k j p.1 y)=1 :=
    (hProb k hk j).2.2.trans (hmass k hk j)
  have hBound := HierarchyMaterialFiniteRate.bound hq hL hsep hδ hδmax hc hc1 hnN ε hε
    (fun k j => μ k j p.1) b P i (Z p.1) p.2 hcur1 hcurTop
    (fun k hk j => (hProb k hk j).2.1) hcurMass (hcarrier p.1 ht)
    hbi (Metric.ball_subset_closedBall hp.2) hpoint hpatch hsame
  have hCanonical : canonicalVelocity (Ω p.1) =
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j p.1)) := by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop p.1 ht x).2.2.2.1
  have hRate : PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p
      (FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j p.1) b P i) =
      HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j p.1) b P i p.2 := by
    simp only [PhysicalHierarchyGradientC1.materialRate,HierarchyMaterialFiniteRate.rate,hCanonical]
  exact ⟨hActual.1,hActual.2.trans hRate,by rw [hActual.2,hRate]; exact hBound.2⟩

end EulerLean.Patch.PhysicalHierarchyMaterialBound
