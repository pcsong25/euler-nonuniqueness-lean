import EulerLean.Patch.HierarchyVelocitySplitting
import EulerLean.Patch.SeparatedCanonicalSpeed

/-!
# Actual cross-configuration speeds and hierarchy core radii

Source PDF31--32. Current probability carriers give all four actual
canonical rows and a cross-configuration speed at most 8*Gamma/ell.
The original Gaussian formulas also give d_n<=R_n at EVERY index.
No nonself-speed estimate, time derivative or stage geometry is assumed.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyConfigurationSpeed
open Set MeasureTheory Euler

theorem d_le_radius {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    Scales.d q L n≤Scales.R L n:=by
  rw [Scales.d_eq_exp,Scales.R]
  apply Real.exp_le_exp.mpr
  have hrho:0≤Scales.rho q-1:=sub_nonneg.mpr (Scales.one_lt_rho hq).le
  have hn:0≤(n:ℝ)^2:=sq_nonneg _
  nlinarith only [mul_nonneg hL (mul_nonneg hrho hn),hL]

theorem configuration_bound {q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k:ℕ} (hnk:n≠k) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀j,Integrable (μ k j) volume)
    (hpos:∀j,∀ᵐy ∂(volume:Measure Plane),0≤μ k j y)
    (hmass:∀j,(∫y:Plane,μ k j y)=1)
    (hcarrier:∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):
    (∀j,Integrable (fun y:Plane=>μ k j y • kernel (x-y)) volume) ∧
      ‖HierarchyVelocitySplitting.configuration q L ε μ k x‖≤
        8*Scales.Gamma q L k/max (Scales.R L n) (Scales.R L k):=by
  have hell:0<max (Scales.R L n) (Scales.R L k):=
    (Scales.R_pos L n).trans_le (le_max_left _ _)
  have hgap (j:Fin 4):=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk
    Z x hx (hcarrier j)
  have hh:=SeparatedCanonicalSpeed.four_component_bound Finset.univ ε hε (μ k)
    (Scales.Gamma_pos q L k).le (half_pos hell) x
    (fun j _=>hμ j) (fun j _=>hpos j) (fun j _=>hmass j) (fun j _=>hgap j)
  refine ⟨fun j=>hh.1 j (Finset.mem_univ j),?_⟩
  change ‖∑j:Fin 4,(Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j) x‖≤_
  apply hh.2.trans_eq
  field_simp
  ring

end EulerLean.Patch.HierarchyConfigurationSpeed
