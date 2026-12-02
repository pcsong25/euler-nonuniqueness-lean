import EulerLean.Patch.EndpointFiniteCanonicalGradientC1
import EulerLean.Patch.PhysicalHierarchyGradientC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.HierarchyMaterialFiniteRate
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual hierarchy material Jacobian from geometry at one interior time

The original canonical history may be larger than the physical slab.
Only current hierarchy carriers/localization at the queried interior time
are used. Genuine endpoint collars and finite spatial differentiation
identify the ORIGINAL remote gradient and material rows before the
proved height-free finite integral bound is applied. All remote indices,
four signed tags, and the full original frozen P/i geometry are retained.
No geometry at other times, reference path/jet, current norm, material
identity, raw norm or outside Euler equation is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EndpointHierarchyMaterialBound
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem material_bound_at {T q L δ c tstar : ℝ} (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1)
    (hstar : tstar ∈ Ioo (0 : ℝ) T) {n N : ℕ} (hnN : n ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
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
    (hCS : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Zstar : Plane)
    (hcarrier : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Zstar+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j tstar y=0)
    (hObs : centroid (μ n 0) tstar ∈ Metric.closedBall
      (Zstar+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (b : Fin 4 → Plane) (P : Finset (Fin 4)) (i : Fin 4)
    (hbi : b i ∈ Metric.closedBall (Zstar+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (hpoint : ∀ j ∈ P.erase i, c*Scales.d q L n ≤ ‖b i-b j‖)
    (hpatch : ∀ j ∈ Finset.univ\P, ∀ᵐ y ∂(volume : Measure Plane),
      μ n j tstar y ≠ 0 → c*Scales.d q L n ≤ ‖b i-y‖)
    (hsame : ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l tstar y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j tstar z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    ∃ U : Set (ℝ × Plane), IsOpen U ∧
      ContDiffOn ℝ 1 (PhysicalHierarchyGradientC1.gradient q L N n ε μ) U ∧
      ∀ x ∈ Metric.closedBall (Zstar+(Scales.R L n : Plane)) (2*δ*Scales.R L n),
        (tstar,x) ∈ U ∧
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j : Fin 4,
          Integrable (ExteriorMaterialRate.materialDensity
            (fun z => (Scales.Gamma q L k*ε j)*μ k j tstar z) x
            (FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j tstar) b P i)
            (canonicalVelocity (Ω tstar))) volume) ∧
        fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (tstar,x)
          (1,FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j tstar) b P i) =
            HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j tstar) b P i x ∧
        ‖fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (tstar,x)
          (1,FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j tstar) b P i)‖ ≤
            (131072/c)*Scales.h L^(2*Scales.beta q-1) := by
  classical
  let K := (Finset.range (N+1)).erase n
  let J : Finset (ℕ × Fin 4) := K.product Finset.univ
  let r := 4*δ*Scales.R L n
  have hr : 0 < r := mul_pos (mul_pos (by norm_num) hδ) (Scales.R_pos L n)
  have hkN (z : ℕ × Fin 4) (hz : z ∈ J) : z.1 ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_product.mp hz).1).2)
  have hnk (z : ℕ × Fin 4) (hz : z ∈ J) : n ≠ z.1 :=
    (Finset.mem_erase.mp (Finset.mem_product.mp hz).1).1.symm
  have hmax (z : ℕ × Fin 4) : 0 < max (Scales.R L n) (Scales.R L z.1) :=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hEndpointSep (z : ℕ × Fin 4) (hz : z ∈ J) :
      r+δ*Scales.R L z.1+max (Scales.R L n) (Scales.R L z.1)/4 ≤
        ‖centroid (μ n 0) tstar-(Zstar+(Scales.R L z.1 : Plane))‖ := by
    have hObs2 := Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_nonneg hδ.le (Scales.R_pos L n).le] :
        δ*Scales.R L n ≤ 2*δ*Scales.R L n) hObs
    have hBase := StoppedHierarchySeparation.ball_gap hL hδ.le hδmax (hnk z hz) Zstar
      (centroid (μ n 0) tstar) (Zstar+(Scales.R L z.1 : Plane)) hObs2
      (Metric.mem_closedBall_self (mul_nonneg hδ.le (Scales.R_pos L z.1).le))
    have hn := mul_le_mul_of_nonneg_left (le_max_left (Scales.R L n) (Scales.R L z.1)) hδ.le
    have hk := mul_le_mul_of_nonneg_left (le_max_right (Scales.R L n) (Scales.R L z.1)) hδ.le
    have hdM := mul_le_mul_of_nonneg_right hδmax (hmax z).le
    dsimp only [r]
    nlinarith only [hBase,hn,hk,hdM,hmax z]
  obtain ⟨I,hI,hstarI,hIT,hU,hSpatial,hG,hRate⟩ :=
    EndpointFiniteCanonicalGradientC1.properties hr hstar hflow hΩtr hΩ1 hΩTop J
      (fun z => Scales.Gamma q L z.1*ε z.2) (fun z => μ z.1 z.2) (fun z => μ₀ z.1 z.2)
      (fun z hz => htr z.1 (hkN z hz) z.2) (fun z hz => h1 z.1 (hkN z hz) z.2)
      (fun z hz => hTop z.1 (hkN z hz) z.2) (fun z hz => hμ z.1 (hkN z hz) z.2)
      (htr n hnN 0) (h1 n hnN 0) (hTop n hnN 0) (hCS n hnN 0) (hμ n hnN 0)
      (fun z => Zstar+(Scales.R L z.1 : Plane)) (fun z => δ*Scales.R L z.1)
      (fun z => max (Scales.R L n) (Scales.R L z.1)/4) (fun z _ => div_pos (hmax z) (by norm_num))
      (fun z hz => hcarrier z.1 (hkN z hz) z.2) hEndpointSep
  let Vpair : ℝ → Plane → Plane := fun t x =>
    ∑ z ∈ J, (Scales.Gamma q L z.1*ε z.2) • canonicalVelocity (μ z.1 z.2 t) x
  let V : ℝ → Plane → Plane := fun t =>
    HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let U : Set (ℝ × Plane) := {p | p.1 ∈ I ∧ p.2 ∈ Metric.ball (centroid (μ n 0) p.1) r}
  have hVeq : Vpair=V := by
    funext t x
    simpa only [Vpair,J,V,K,Finset.product_eq_sprod,HierarchyExteriorFiniteGradient.field] using
      Finset.sum_product K (Finset.univ : Finset (Fin 4))
        (fun z : ℕ × Fin 4 => (Scales.Gamma q L z.1*ε z.2) • canonicalVelocity (μ z.1 z.2 t) x)
  have hGpair : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (Vpair p.1) p.2) U := hG
  rw [hVeq] at hGpair
  have hActual : ContDiffOn ℝ 1 (PhysicalHierarchyGradientC1.gradient q L N n ε μ) U := hGpair
  have hReceiver (x : Plane)
      (hx : x ∈ Metric.closedBall (Zstar+(Scales.R L n : Plane)) (2*δ*Scales.R L n)) :
      (tstar,x) ∈ U := by
    refine ⟨hstarI,Metric.mem_ball.mpr ?_⟩
    have htri := dist_triangle x (Zstar+(Scales.R L n : Plane)) (centroid (μ n 0) tstar)
    have hh := Metric.mem_closedBall.mp hObs
    rw [dist_comm] at hh
    dsimp only [r]
    nlinarith only [htri,Metric.mem_closedBall.mp hx,hh,mul_pos hδ (Scales.R_pos L n)]
  have ht : tstar ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hstar
  have hCurrent1 (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) tstar ht).1
  have hCurrentTop (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (hTop k hk j) tstar ht).1
  have hProbability (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at tstar ht)
      (htr k hk j tstar ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hMass (k : ℕ) (hk : k ≤ N) (j : Fin 4) : (∫ y : Plane, μ k j tstar y)=1 :=
    (hProbability k hk j).2.2.trans (hmass k hk j)
  have hCanonical : canonicalVelocity (Ω tstar) =
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun k j => μ k j tstar)) := by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop tstar ht x).2.2.2.1
  refine ⟨U,hU,hActual,?_⟩
  intro x hx
  let v := FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j tstar) b P i
  have hPoint := hRate (tstar,x) (hReceiver x hx) v
  change (∀ z ∈ J, Integrable (ExteriorMaterialRate.materialDensity
    (fun y => (Scales.Gamma q L z.1*ε z.2)*μ z.1 z.2 tstar y) x v
      (canonicalVelocity (Ω tstar))) volume) ∧
    fderiv ℝ (fun p : ℝ × Plane => fderiv ℝ (Vpair p.1) p.2) (tstar,x) (1,v) = _ at hPoint
  rw [hVeq] at hPoint
  have hRateEq : (∑ z ∈ J, ∫ y : Plane, ExteriorMaterialRate.materialDensity
      (fun a => (Scales.Gamma q L z.1*ε z.2)*μ z.1 z.2 tstar a) x v
      (canonicalVelocity (Ω tstar)) y) =
      HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j tstar) b P i x := by
    simpa only [J,K,Finset.product_eq_sprod,HierarchyMaterialFiniteRate.rate,hCanonical,v] using
      Finset.sum_product K (Finset.univ : Finset (Fin 4))
        (fun z : ℕ × Fin 4 => ∫ y : Plane, ExteriorMaterialRate.materialDensity
          (fun a => (Scales.Gamma q L z.1*ε z.2)*μ z.1 z.2 tstar a) x v
          (canonicalVelocity (Ω tstar)) y)
  have hJac : fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (tstar,x) (1,v)=
      HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j tstar) b P i x :=
    hPoint.2.trans hRateEq
  have hBound := HierarchyMaterialFiniteRate.bound hq hL hScale hδ.le hδmax hc hc1 hnN ε hε
    (fun k j => μ k j tstar) b P i Zstar x hCurrent1 hCurrentTop
    (fun k hk j => (hProbability k hk j).2.1) hMass hcarrier hbi hx hpoint hpatch hsame
  refine ⟨hReceiver x hx,?_,hJac,?_⟩
  · intro k hk j
    exact hPoint.1 (k,j) (Finset.mem_product.mpr ⟨hk,Finset.mem_univ j⟩)
  · change ‖fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (tstar,x) (1,v)‖ ≤ _
    rw [hJac]
    exact hBound.2

end EulerLean.Patch.EndpointHierarchyMaterialBound
