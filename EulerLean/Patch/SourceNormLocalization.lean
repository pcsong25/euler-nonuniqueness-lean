import EulerLean.Patch.NeutralPairNormLocalization

/-!
# General source exterior coefficients under genuine local extension

The radii below are DIRECT receiving-ball radii: instantiate them with
the source's 2*r when appropriate. Open-neighborhood equality preserves
the actual spatial, second spatial and frozen material jets. Center
values preserve every true source point velocity, with arbitrary finite
circulations. All frozen directions and receiving balls remain independent.

Finite raw extended bounds precede the real norm comparisons. There is
no cross-center quotient in the general Lemma 3.2 coefficient A. No flow,
centroid regularity, temporal integrability or numerical budget is assumed.
The defect equality retains the same actual density and mean-frame data.
-/

noncomputable section
namespace EulerLean.Patch.SourceNormLocalization

open Set Filter MeasureTheory MaterialStreamHessian
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sourcePointVelocity_congr (ε : ι → ℝ) {b : ι → ℝ → Plane}
    {W V : ℝ → Plane → Plane} {t : ℝ}
    (he : ∀ i, W t (b i t) = V t (b i t)) :
    PrescribedExteriorTransport.sourcePointVelocity ε b W t =
      PrescribedExteriorTransport.sourcePointVelocity ε b V t := by
  funext i
  simp only [PrescribedExteriorTransport.sourcePointVelocity, he i]

theorem sourceDefect_congr (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (c a : ℝ → Plane) (Ω : ℝ → ℝ) {W V : ℝ → Plane → Plane} {t : ℝ}
    (he : ∀ i, W t (ClusterCorrectedTransport.centers μ i t) =
      V t (ClusterCorrectedTransport.centers μ i t)) :
    PrescribedExteriorTransport.sourceDefect ε μ W c a Ω t =
      PrescribedExteriorTransport.sourceDefect ε μ V c a Ω t := by
  unfold PrescribedExteriorTransport.sourceDefect PrescribedExteriorTransport.sourceRelativeVelocity
  rw [sourcePointVelocity_congr ε he]

theorem norms_le (ε : ι → ℝ) {s r t : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {b : ι → ℝ → Plane} {W V : ℝ → Plane → Plane}
    {N S : Set (ℝ × Plane)} (hN : IsOpen N)
    (he : EqOn (Function.uncurry W) (Function.uncurry V) N)
    (hsmall : ∀ j x, x ∈ Metric.closedBall (b j t) s → (t, x) ∈ N)
    (hS : IsOpen S) (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hlarge : ∀ j x, x ∈ Metric.closedBall (b j t) r → (t, x) ∈ S) :
    SourceExteriorNormIdentification.spatialNorm s b W t ≤
        SourceExteriorNormIdentification.spatialNorm r b V t ∧
      SourceExteriorNormIdentification.materialNorm s ε b W t ≤
        SourceExteriorNormIdentification.materialNorm r ε b V t ∧
      SourceExteriorNormIdentification.hessianNorm s b W t ≤
        SourceExteriorNormIdentification.hessianNorm r b V t := by
  have hr : 0 < r := hs.trans_le hsr
  have hn := SourceExteriorNormIdentification.norms_nonneg r ε b V t
  have hNbh : MeasurableSet (SourceExteriorNormIdentification.neighborhood s b t) :=
    (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet
  have hcenter (i : ι) : W t (b i t) = V t (b i t) :=
    he (hsmall i _ (Metric.mem_closedBall_self hs.le))
  have hpointVelocity := sourcePointVelocity_congr ε hcenter
  have hpoint (i j : ι) (x : Plane) (hx : x ∈ Metric.closedBall (b j t) s) :
      ‖spatialJacobian (Function.uncurry W) (t, x)‖ ≤
          SourceExteriorNormIdentification.spatialNorm r b V t ∧
      ‖materialJacobian (Function.uncurry W)
          (PrescribedExteriorTransport.sourcePointVelocity ε b W t i) (t, x)‖ ≤
          SourceExteriorNormIdentification.materialNorm r ε b V t ∧
      ‖spatialHessian (Function.uncurry W) (t, x)‖ ≤
          SourceExteriorNormIdentification.hessianNorm r b V t := by
    have hg : Function.uncurry W =ᶠ[𝓝 (t, x)] Function.uncurry V := by
      filter_upwards [hN.mem_nhds (hsmall j x hx)] with q hq
      exact he hq
    have hj := NeutralPairNormLocalization.derivative_fields_congr hg
      (PrescribedExteriorTransport.sourcePointVelocity ε b W t i)
    rw [hj.1, hj.2.1, hj.2.2, hpointVelocity]
    exact SourceExteriorNormIdentification.source_norms_bound hr ε hS hV hlarge i j
      (Metric.closedBall_subset_closedBall hsr hx)
  have hAae : ∀ᵐ x ∂((volume : Measure Plane).restrict
      (SourceExteriorNormIdentification.neighborhood s b t)),
      ‖spatialJacobian (Function.uncurry W) (t, x)‖ ≤
        SourceExteriorNormIdentification.spatialNorm r b V t := by
    filter_upwards [ae_restrict_mem hNbh] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hpoint j j x (Metric.ball_subset_closedBall hj)).1
  have hAraw := eLpNormEssSup_le_of_ae_bound
    (F := Plane →L[ℝ] Plane)
    (μ := (volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood s b t))
    (f := fun x : Plane => spatialJacobian (Function.uncurry W) (t, x))
    (C := SourceExteriorNormIdentification.spatialNorm r b V t) hAae
  have hA : SourceExteriorNormIdentification.spatialNorm s b W t ≤
      SourceExteriorNormIdentification.spatialNorm r b V t :=
    ENNReal.toReal_le_of_le_ofReal hn.1 hAraw
  have hHae : ∀ᵐ x ∂((volume : Measure Plane).restrict
      (SourceExteriorNormIdentification.neighborhood s b t)),
      ‖spatialHessian (Function.uncurry W) (t, x)‖ ≤
        SourceExteriorNormIdentification.hessianNorm r b V t := by
    filter_upwards [ae_restrict_mem hNbh] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hpoint j j x (Metric.ball_subset_closedBall hj)).2.2
  have hHraw := eLpNormEssSup_le_of_ae_bound
    (F := Plane →L[ℝ] Plane →L[ℝ] Plane)
    (μ := (volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood s b t))
    (f := fun x : Plane => spatialHessian (Function.uncurry W) (t, x))
    (C := SourceExteriorNormIdentification.hessianNorm r b V t) hHae
  have hH : SourceExteriorNormIdentification.hessianNorm s b W t ≤
      SourceExteriorNormIdentification.hessianNorm r b V t :=
    ENNReal.toReal_le_of_le_ofReal hn.2.2 hHraw
  have hB : SourceExteriorNormIdentification.materialNorm s ε b W t ≤
      SourceExteriorNormIdentification.materialNorm r ε b V t := by
    apply ENNReal.toReal_le_of_le_ofReal hn.2.1
    apply Finset.sup_le
    intro i _
    have hBae : ∀ᵐ x ∂((volume : Measure Plane).restrict
        (SourceExteriorNormIdentification.neighborhood s b t)),
        ‖materialJacobian (Function.uncurry W)
          (PrescribedExteriorTransport.sourcePointVelocity ε b W t i) (t, x)‖ ≤
          SourceExteriorNormIdentification.materialNorm r ε b V t := by
      filter_upwards [ae_restrict_mem hNbh] with x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact (hpoint i j x (Metric.ball_subset_closedBall hj)).2.1
    exact eLpNormEssSup_le_of_ae_bound
      (F := Plane →L[ℝ] Plane)
      (μ := (volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood s b t))
      (f := fun x : Plane => materialJacobian (Function.uncurry W)
        (PrescribedExteriorTransport.sourcePointVelocity ε b W t i) (t, x))
      (C := SourceExteriorNormIdentification.materialNorm r ε b V t) hBae
  exact ⟨hA, hB, hH⟩

end EulerLean.Patch.SourceNormLocalization
