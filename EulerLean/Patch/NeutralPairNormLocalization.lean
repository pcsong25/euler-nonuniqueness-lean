import EulerLean.Patch.NeutralPairSourceNorms

/-!
# Literal pair norms survive a genuine local field extension

Actual open-neighborhood equality preserves the true spatial, spatial
second and frozen material derivatives. On smaller receiving balls the
literal pair A/B/H norms are bounded by the ORIGINAL norms on the larger
union, including the SAME cross-center quotient and ALL frozen directions.
Finite extended bounds precede every toReal comparison. No flow, centroid
regularity, coefficient integrability or numerical budget is assumed.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairNormLocalization

open Set Filter MeasureTheory MaterialStreamHessian
open scoped ENNReal Topology

theorem derivative_fields_congr {W V : ℝ × Plane → Plane} {p : ℝ × Plane}
    (he : W =ᶠ[𝓝 p] V) (v : Plane) :
    spatialJacobian W p = spatialJacobian V p ∧
      spatialHessian W p = spatialHessian V p ∧
      materialJacobian W v p = materialJacobian V v p := by
  have hJ : spatialJacobian W =ᶠ[𝓝 p] spatialJacobian V := by
    filter_upwards [eventually_eventually_nhds.2 he] with q hq
    change W =ᶠ[𝓝 q] V at hq
    have hs : Tendsto (fun x : Plane => (q.1, x)) (𝓝 q.2) (𝓝 q) :=
      continuousAt_const.prodMk continuousAt_id
    exact (hq.comp_tendsto hs).fderiv_eq
  have hs : Tendsto (fun x : Plane => (p.1, x)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨hJ.eq_of_nhds,
    (hJ.comp_tendsto hs).fderiv_eq,
    congrArg (fun D : (ℝ × Plane) →L[ℝ] (Plane →L[ℝ] Plane) => D (1, v))
      (hJ.fderiv_eq (𝕜 := ℝ))⟩

theorem norms_le {s r t : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {b : Fin 2 → ℝ → Plane} {W V : ℝ → Plane → Plane}
    {N S : Set (ℝ × Plane)} (hN : IsOpen N)
    (he : EqOn (Function.uncurry W) (Function.uncurry V) N)
    (hsmall : ∀ i x, x ∈ Metric.closedBall (b i t) (2 * s) → (t, x) ∈ N)
    (hS : IsOpen S) (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) S)
    (hlarge : ∀ i x, x ∈ Metric.closedBall (b i t) (2 * r) → (t, x) ∈ S) :
    NeutralPairSourceNorms.spatialNorm s b W t ≤ NeutralPairSourceNorms.spatialNorm r b V t ∧
      NeutralPairSourceNorms.materialNorm s b W t ≤ NeutralPairSourceNorms.materialNorm r b V t ∧
      NeutralPairSourceNorms.hessianNorm s b W t ≤ NeutralPairSourceNorms.hessianNorm r b V t ∧
      NeutralPairSourceNorms.budget s b W t ≤ NeutralPairSourceNorms.budget r b V t := by
  have hr : 0 < r := hs.trans_le hsr
  have hn := NeutralPairSourceNorms.norms_nonneg r b V t
  have hNbh : MeasurableSet (SourceExteriorNormIdentification.neighborhood (2 * s) b t) :=
    (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet
  have hcenter (i : Fin 2) : W t (b i t) = V t (b i t) :=
    he (hsmall i _ (Metric.mem_closedBall_self (by positivity)))
  have hpoint (i j : Fin 2) (x : Plane) (hx : x ∈ Metric.closedBall (b j t) (2 * s)) :
      ‖spatialJacobian (Function.uncurry W) (t, x)‖ ≤ NeutralPairSourceNorms.spatialNorm r b V t ∧
      ‖materialJacobian (Function.uncurry W) (-EulerLean.kernel (b 0 t - b 1 t) + W t (b i t)) (t, x)‖ ≤
        NeutralPairSourceNorms.materialNorm r b V t ∧
      ‖spatialHessian (Function.uncurry W) (t, x)‖ ≤ NeutralPairSourceNorms.hessianNorm r b V t := by
    have hg : Function.uncurry W =ᶠ[𝓝 (t, x)] Function.uncurry V := by
      filter_upwards [hN.mem_nhds (hsmall j x hx)] with q hq
      exact he hq
    have hj := derivative_fields_congr hg (-EulerLean.kernel (b 0 t - b 1 t) + W t (b i t))
    have hbound := NeutralPairSourceNorms.source_norms_bound hr hS hV hlarge i j
      (Metric.closedBall_subset_closedBall (by linarith : 2 * s ≤ 2 * r) hx)
    rw [hj.1, hj.2.1, hj.2.2, hcenter i]
    exact hbound
  have hspatial : (eLpNorm (fun x => spatialJacobian (Function.uncurry W) (t, x)) ⊤
      ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * s) b t))).toReal ≤
        NeutralPairSourceNorms.spatialNorm r b V t := by
    apply ENNReal.toReal_le_of_le_ofReal hn.1
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound (C := NeutralPairSourceNorms.spatialNorm r b V t)
    filter_upwards [ae_restrict_mem hNbh] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hpoint 0 j x (Metric.ball_subset_closedBall hj)).1
  have hH : NeutralPairSourceNorms.hessianNorm s b W t ≤ NeutralPairSourceNorms.hessianNorm r b V t := by
    have hAE : ∀ᵐ x ∂((volume : Measure Plane).restrict
        (SourceExteriorNormIdentification.neighborhood (2 * s) b t)),
        ‖spatialHessian (Function.uncurry W) (t, x)‖ ≤ NeutralPairSourceNorms.hessianNorm r b V t := by
      filter_upwards [ae_restrict_mem hNbh] with x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact (hpoint 0 j x (Metric.ball_subset_closedBall hj)).2.2
    have hraw := eLpNormEssSup_le_of_ae_bound
      (F := Plane →L[ℝ] Plane →L[ℝ] Plane)
      (μ := (volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * s) b t))
      (f := fun x : Plane => spatialHessian (Function.uncurry W) (t, x))
      (C := NeutralPairSourceNorms.hessianNorm r b V t) hAE
    change (eLpNorm (fun x => spatialHessian (Function.uncurry W) (t, x)) ⊤
      ((volume : Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2 * s) b t))).toReal ≤ _
    exact ENNReal.toReal_le_of_le_ofReal hn.2.2 hraw
  have hB : NeutralPairSourceNorms.materialNorm s b W t ≤ NeutralPairSourceNorms.materialNorm r b V t := by
    rw [NeutralPairSourceNorms.materialNorm_eq_literal]
    apply ENNReal.toReal_le_of_le_ofReal hn.2.1
    apply Finset.sup_le
    intro i _
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound (C := NeutralPairSourceNorms.materialNorm r b V t)
    filter_upwards [ae_restrict_mem hNbh] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (hpoint i j x (Metric.ball_subset_closedBall hj)).2.1
  have hA : NeutralPairSourceNorms.spatialNorm s b W t ≤ NeutralPairSourceNorms.spatialNorm r b V t := by
    apply max_le hspatial
    simp only [NeutralPairSourceNorms.crossRatio, hcenter]
    exact le_max_right _ _
  refine ⟨hA, hB, hH, ?_⟩
  have hH0 := (NeutralPairSourceNorms.norms_nonneg s b W t).2.2
  unfold NeutralPairSourceNorms.budget
  nlinarith only [hA, hB, hH, hH0, hn.2.2]

end EulerLean.Patch.NeutralPairNormLocalization
