import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Scales.ExteriorClockCosts

/-!
# Actual normalized source four-term norm cost

Source PDF pp.23--24, (3.11)--(3.12). Literal normalized A+B+H+H^2,
with FULL frozen-index material maximum on the WHOLE receiver union,
is genuinely interval integrable and has exactly the physical weighted
cost integral. The original tau=d^2/Gamma remains fixed. Actual spatial
infinity is used on each closed receiver; actual material jets require
only physical G C1 on an open set at INTERIOR times. Endpoints are null,
not assigned material jets. Genuine physical-cost integrability is an
honest input; no normalized norm identity or integrability is assumed.
Radius r here is a generic receiving radius (use 2*r_source).
-/

noncomputable section
namespace EulerLean.Patch.SourceNormalizedNormCostC1
open Set Filter MeasureTheory MaterialStreamHessian SourceNormalizationJetsC1
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cost (r : ℝ) (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  SourceExteriorNormIdentification.spatialNorm r b V t +
  SourceExteriorNormIdentification.materialNorm r ε b V t +
  SourceExteriorNormIdentification.hessianNorm r b V t +
  (SourceExteriorNormIdentification.hessianNorm r b V t)^2

theorem integral_eq (q L : ℝ) (n : ℕ) {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S) (tin : ℝ)
    (ε : ι → ℝ) (b : ι → ℝ → Plane) (V : ℝ → Plane → Plane)
    {U : ℝ → Set Plane} (hU : ∀ s ∈ Icc (0 : ℝ) S, IsOpen (U s))
    (hSlice : ∀ s ∈ Icc (0 : ℝ) S,
      ContDiffOn ℝ (⊤ : ℕ∞) (V (time tin (Scales.tau q L n) s)) (U s))
    (hSpatial : ∀ s ∈ Icc (0 : ℝ) S, ∀ j x,
      x ∈ Metric.closedBall (b j (time tin (Scales.tau q L n) s)) (Scales.d q L n*r) → x ∈ U s)
    {D : Set (ℝ × Plane)} (hD : IsOpen D)
    (hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) D)
    (hMaterial : ∀ s ∈ Ioo (0 : ℝ) S, ∀ j x,
      x ∈ Metric.closedBall (b j (time tin (Scales.tau q L n) s)) (Scales.d q L n*r) →
        (time tin (Scales.tau q L n) s,x) ∈ D)
    (hI : IntervalIntegrable (fun t => Scales.ExteriorClockCosts.physicalCost q L n
      (SourceExteriorNormIdentification.spatialNorm (Scales.d q L n*r) b V t)
      (SourceExteriorNormIdentification.materialNorm (Scales.d q L n*r) (fun j => Scales.Gamma q L n*ε j) b V t)
      (SourceExteriorNormIdentification.hessianNorm (Scales.d q L n*r) b V t))
      volume tin (tin+Scales.tau q L n*S)) :
    IntervalIntegrable (cost r ε (centers tin (Scales.tau q L n) (Scales.d q L n) b)
      (velocity tin (Scales.tau q L n) (Scales.d q L n) V)) volume 0 S ∧
      (∫ s in 0..S,cost r ε (centers tin (Scales.tau q L n) (Scales.d q L n) b)
        (velocity tin (Scales.tau q L n) (Scales.d q L n) V) s) =
      ∫ t in tin..tin+Scales.tau q L n*S,Scales.ExteriorClockCosts.physicalCost q L n
        (SourceExteriorNormIdentification.spatialNorm (Scales.d q L n*r) b V t)
        (SourceExteriorNormIdentification.materialNorm (Scales.d q L n*r) (fun j => Scales.Gamma q L n*ε j) b V t)
        (SourceExteriorNormIdentification.hessianNorm (Scales.d q L n*r) b V t) := by
  let A := SourceExteriorNormIdentification.spatialNorm (Scales.d q L n*r) b V
  let B := SourceExteriorNormIdentification.materialNorm (Scales.d q L n*r) (fun j => Scales.Gamma q L n*ε j) b V
  let H := SourceExteriorNormIdentification.hessianNorm (Scales.d q L n*r) b V
  let F := cost r ε (centers tin (Scales.tau q L n) (Scales.d q L n) b)
    (velocity tin (Scales.tau q L n) (Scales.d q L n) V)
  let J := fun s => Scales.ExteriorClockCosts.normalizedCost q L n
    (A (time tin (Scales.tau q L n) s)) (B (time tin (Scales.tau q L n) s))
    (H (time tin (Scales.tau q L n) s))
  have hScalar := Scales.ExteriorClockCosts.normalized_integral_eq q L n A B H tin S hI
  have hEqOpen : F =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 S)] J := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hc := Ioo_subset_Icc_self hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hA,hH⟩ := SourceNormalizationNormsC1.spatial_norms
      (Scales.d_pos q L n) (Scales.Gamma_pos q L n) rfl hr tin s b V (hU s hc) (hSlice s hc) (hSpatial s hc)
    obtain ⟨_,_,_,_,_,hB⟩ := SourceNormalizationNormsC1.material_norm
      (Scales.d_pos q L n) (Scales.Gamma_pos q L n) rfl hr tin s ε b V hD hG (hMaterial s hs)
    change SourceExteriorNormIdentification.spatialNorm r
        (centers tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) b)
        (velocity tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) V) s +
      SourceExteriorNormIdentification.materialNorm r ε
        (centers tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) b)
        (velocity tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) V) s +
      SourceExteriorNormIdentification.hessianNorm r
        (centers tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) b)
        (velocity tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) V) s +
      SourceExteriorNormIdentification.hessianNorm r
        (centers tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) b)
        (velocity tin (Scales.d q L n ^ 2 / Scales.Gamma q L n) (Scales.d q L n) V) s ^ 2 = _
    rw [hA,hB,hH]
    rfl
  have hEqClosed : F =ᵐ[(volume : Measure ℝ).restrict (Icc 0 S)] J := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hEqOpen
  have hActualI : IntervalIntegrable F volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hScalar.1).congr hEqClosed.symm)
  have hEqO : F =ᵐ[(volume : Measure ℝ).restrict (uIoc 0 S)] J := by
    rw [uIoc_of_le hS]
    exact hEqClosed.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  exact ⟨hActualI,(intervalIntegral.integral_congr_ae_restrict hEqO).trans hScalar.2⟩

end EulerLean.Patch.SourceNormalizedNormCostC1
