import EulerLean.Patch.PhysicalHierarchyMaterialBound
import EulerLean.Patch.HierarchyMaterialSpatialNorm
import EulerLean.Patch.MaterialStreamHessian

/-!
# Genuine raw norms of the actual physical material Jacobian

Source PDF pp.30--32, the material-gradient norm in (4.3)--(4.4).
The function below is literally MaterialStreamHessian.materialJacobian of
the original finite exterior field, in the physical frozen point direction.
The original RLF and INITIAL partition/probability data derive its actual
Jacobian identity and sharp pointwise bound. Current geometry alone is
retained as the honest stopped-regime input.

The true material Jacobian is identified on the WHOLE open receiving ball
with the genuinely measurable original integral rate. Only afterward are
its spatial measurability, L-infinity membership and RAW extended norm
proved; raw finiteness precedes the real norm bound. Time is INTERIOR:
no arbitrary original tag extension is given an endpoint jet, and no time
measurability of spatial essential norms is inferred.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyMaterialNorm
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def material (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (b : Fin 4 → Plane)
    (P : Finset (Fin 4)) (i : Fin 4) (t : ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  MaterialStreamHessian.materialJacobian
    (fun p : ℝ × Plane => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1) p.2)
    (FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j t) b P i) (t,x)

theorem essential_norm_bound {T q L δ c : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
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
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (b : Fin 4 → Plane) (P : Finset (Fin 4)) (i : Fin 4)
    (hbi : b i ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n))
    (hpoint : ∀ j ∈ P.erase i, c*Scales.d q L n ≤ ‖b i-b j‖)
    (hpatch : ∀ j ∈ Finset.univ\P, ∀ᵐ y ∂(volume : Measure Plane),
      μ n j t y ≠ 0 → c*Scales.d q L n ≤ ‖b i-y‖)
    (hsame : ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l t y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j t z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let S := Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
    let F := material q L N n ε μ b P i t
    let C := (131072/c)*Scales.h L^(2*Scales.beta q-1)
    (∀ x ∈ S, F x=HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j t) b P i x) ∧
      AEStronglyMeasurable F ((volume : Measure Plane).restrict S) ∧
      MemLp F ⊤ ((volume : Measure Plane).restrict S) ∧
      eLpNorm F ⊤ ((volume : Measure Plane).restrict S) ≤ ENNReal.ofReal C ∧
      eLpNorm F ⊤ ((volume : Measure Plane).restrict S) < ⊤ ∧
      (eLpNorm F ⊤ ((volume : Measure Plane).restrict S)).toReal ≤ C := by
  dsimp only
  let S := Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let F := material q L N n ε μ b P i t
  have hActual (x : Plane) (hx : x ∈ S) :=
    PhysicalHierarchyMaterialBound.material_jacobian_bound hT hq hL hsep hδ hδmax hc hc1 hnN ε hε
      hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ hcarrier
      (t,x) ⟨ht,hx⟩ b P i hbi hpoint hpatch hsame
  have hEq (x : Plane) (hx : x ∈ S) :
      F x=HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => μ k j t) b P i x :=
    (hActual x hx).2.1
  have hm (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j)
      t ⟨ht.1.le,ht.2.le⟩).1
  have hRate := HierarchyMaterialSpatialNorm.rate_aestronglyMeasurable (q := q) (n := n) hL hδ hδmax ε
    (fun k j => μ k j t) b P i (Z t) (fun k hk j => (hm k hk j).aestronglyMeasurable)
    (hcarrier t ⟨ht.1.le,ht.2.le⟩)
  have hASM : AEStronglyMeasurable F ((volume : Measure Plane).restrict S) :=
    hRate.congr ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => (hEq x hx).symm))
  have hBound : ∀ᵐ x ∂((volume : Measure Plane).restrict S),
      ‖F x‖ ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => (hActual x hx).2.2)
  have hRaw := eLpNormEssSup_le_of_ae_bound hBound
  rw [←eLpNorm_exponent_top] at hRaw
  have hFinite := hRaw.trans_lt ENNReal.ofReal_lt_top
  have hC : 0 ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) :=
    mul_nonneg (div_nonneg (by norm_num) hc.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  exact ⟨hEq,hASM,memLp_top_of_bound hASM _ hBound,hRaw,hFinite,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hC)⟩

end EulerLean.Patch.PhysicalHierarchyMaterialNorm
