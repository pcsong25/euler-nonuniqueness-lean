import EulerLean.Patch.VariableCoreActiveGaps
import EulerLean.Patch.NonselfMaterialWideBall

/-!
# Frozen point-direction material bounds with variable local core radii

Source PDF pp.28--32, the stage-dependent carriers and the integral side
of (4.5). Every index retains its actual local allowance sigma_j and
carrier sigma_j*d_j/32. A prior positive cGap below all sigma_j supplies
uniform active-source gaps through VariableCoreActiveGaps. Actual original
signed rows are integrable before spatial smoothness or norm estimates.

The observed receiver remains on the ORIGINAL sigma_k*d_k/4 ball. The
proved update of only the observed point to x makes the lower material
estimate's receiver displacement zero; it does not change any density.
The direction V(x) is then fixed in SPACE while the material integral is
differentiated. Constants 33554432/cGap^4 and 16/cGap precede every order,
cutoff, stage allowance and current history. No false carrier inclusion
into a smaller cGap*d/32 ball is used.

This is a fixed-time spatial material-INTEGRAL consumer of honest current
probability/carrier geometry. No actual centroid direction, mixed time
Jacobian, endpoint material derivative, stage transition or full common
bootstrap is assumed or concluded.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.VariableCoreMaterialPointBound
open Set MeasureTheory Euler

theorem point_direction_bound {q L δ cGap : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hScale : Real.log 2≤3*Scales.alpha q*L) (hδ : 0≤δ) (hδmax : δ≤1/64)
    (hc : 0<cGap) (hMargin : Scales.h L/4≤δ) {k N : ℕ} (hkN : k≤N)
    (ε : Fin 4→ℝ) (hε : ∀ j, |ε j|=1)
    (μ : ℕ→Fin 4→Plane→ℝ) (b : ℕ→Fin 4→Plane) (σ : ℕ→ℝ)
    (hσ : ∀ j≤N, cGap≤σ j) (hσhi : ∀ j≤N, σ j≤1) (i : Fin 4) (Z x : Plane)
    (h1 : ∀ j≤N, ∀ l, MemLp (μ j l) 1 volume)
    (hTop : ∀ j≤N, ∀ l, MemLp (μ j l) ⊤ volume)
    (hpos : ∀ j≤N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0≤μ j l y)
    (hmass : ∀ j≤N, ∀ l, (∫ y : Plane, μ j l y)=1)
    (hcarrier : ∀ j≤N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l y=0)
    (hbi : b k i∈Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j≤N, ∀ l : Fin 4, ∀ v∈Finset.univ.erase l,
      σ j*Scales.d q L j≤‖b j l-b j v‖)
    (hLocal : ∀ j≤N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (b j l) (σ j*Scales.d q L j/32) → μ j l y=0)
    (hx : x∈Metric.closedBall (b k i) (σ k*Scales.d q L k/4)) (m : ℕ) :
    let s := NonselfMaterialCentroidIndexing.indices N k i
    let a := fun p : ℕ×Fin 4 => Scales.Gamma q L p.1*ε p.2
    let ρ := fun p : ℕ×Fin 4 => μ p.1 p.2
    let V := HierarchyVelocitySplitting.nonself q L N k i ε μ
    let F := NonselfMaterialCentroidAlgebra.field s a ρ (V x)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))
    (∀ p∈s, Integrable (ExteriorMaterialRate.materialDensity
      (fun y => a p*ρ p y) x (V x)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) F x ∧
    ‖iteratedFDeriv ℝ m F x‖≤(33554432/cGap^4)*(16/cGap)^m*(m.factorial : ℝ)/
      ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
  let b' := Function.update (b k) i x
  have hd := Scales.d_pos q L k
  have hc1 : cGap≤1 := (hσ k hkN).trans (hσhi k hkN)
  have hGeom := VariableCoreActiveGaps.properties (I := Iic N) hc (Scales.d q L) σ
    (fun j _ => Scales.d_pos q L j) hσ hσhi b μ hsep hLocal
  have hGap := hGeom.1
  have hPatch := hGeom.2.1 k hkN i x hx
  have hRadius : σ k*Scales.d q L k/4≤δ*Scales.R L k := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hσhi k hkN) hd.le) (by norm_num : (0 : ℝ)≤4)).trans
    simpa only [one_mul] using NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le (by norm_num : (0 : ℝ)≤1)
      (by simpa only [mul_one] using hMargin) k
  have hxConfig : x∈Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) := by
    have hBall : Metric.closedBall (b k i) (σ k*Scales.d q L k/4) ⊆
        Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
      Metric.closedBall_subset_closedBall' (by
        have hh := Metric.mem_closedBall.mp hbi
        linarith only [hh,hRadius])
    exact hBall hx
  have hOld := NonselfMaterialAllDerivatives.all_orders hq hL hScale hδ hδmax
    (half_pos hc) (by linarith only [hc1] : cGap/2≤1) hkN ε hε μ b' i Z x
    h1 hTop hpos hmass hcarrier (by simpa only [b',Function.update_self] using hxConfig)
    hxConfig (by simp only [b',Function.update_self,sub_self,norm_zero]; positivity)
    (by simpa only [b',Function.update_self] using hPatch) hGap m
  have hVe : FrozenComponentVelocity.physical q L N k ε μ b' {i} i=
      HierarchyVelocitySplitting.nonself q L N k i ε μ x := by
    rw [HierarchyMaterialRemoteAllDerivatives.frozen_singleton_eq_nonself]
    simp only [b',Function.update_self]
  have hEq := NonselfMaterialCentroidIndexing.frozen_field_eq q L hkN ε μ b' i
  rw [hVe] at hEq
  have hBase : (2097152/(cGap/2)^4)*(8/(cGap/2))^m=
      (33554432/cGap^4)*(16/cGap)^m := by
    congr 1
    · field_simp
      ring
    · congr 1
      field_simp
      ring
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hmem := NonselfMaterialCentroidIndexing.mem_indices.mp hp
    simpa only [hVe] using hOld.1 p.1 hmem.1 p.2 hmem.2
  · rw [hEq]
    exact hOld.2.1
  · rw [hEq]
    simpa only [hBase] using hOld.2.2.2

end EulerLean.Patch.VariableCoreMaterialPointBound
