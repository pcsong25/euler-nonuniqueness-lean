import EulerLean.Patch.OffSourceMaterialContinuity
import EulerLean.Euler.OffSourceKernelSecondDerivative

/-!
# Joint continuity of the actual off-source canonical Hessian

Source PDF pp.30--31, joint spatial derivatives of transported off-source
fields. The parameter space is arbitrary. Actual strong L1 density
classes, a continuous observer and a compact active off-pole pair tube
construct genuine tensor-row integrability and continuity of its integral.
The cutoff is built internally and preserves the ORIGINAL fderiv(fderiv K)
row on active sources. No tensor, derivative or continuity is assigned.

The genuine off-source dominated derivative theorem and bounded
postcomposition with the proved antiLinearMap identify the integral with
the FULL real Frechet derivative of the original canonical gradient.
Only after these integrability and derivative certificates is continuity
of the ACTUAL Hessian concluded. Neither velocity continuity, pointwise
density continuity, a transport equation nor temporal smoothness is used.

The local ContinuousENorm value below is the PRIMARY canonical one from
the nested operator's seminormed group. It resolves an instance-search
diamond; no topology, operator norm or mathematical hypothesis changes.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceHessianContinuity
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped Topology

variable {A : Type*} [TopologicalSpace A]

theorem continuous_hessian {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    (μ : A → Plane → ℝ) (hμ : ∀ t, MemLp (μ t) 1 volume)
    (hμc : Continuous (fun t => (hμ t).toLp (μ t)))
    (a : A → Plane) (ha : Continuous a)
    (hTube : ∀ t, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    by
      let : ContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
        @SeminormedAddGroup.toContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) inferInstance
      exact (∀ t, Integrable (fun y : Plane => μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) volume) ∧
      (∀ t, HasFDerivAt (fderiv ℝ (canonicalVelocity (μ t)))
        (∫ y : Plane, μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) (a t)) ∧
      Continuous (fun t => fderiv ℝ (fderiv ℝ (canonicalVelocity (μ t))) (a t)) := by
  let : ContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
    @SeminormedAddGroup.toContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) inferInstance
  obtain ⟨H,hH,heH⟩ := OffSourceMaterialContinuity.exists_cutoff_secondOperator hK hgap
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (t : A) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ t y=0 := by
    filter_upwards [hTube t] with y hy hn
    by_contra hz
    exact hn ⟨(a t,y),hy hz,rfl⟩
  have hF : Continuous (fun p : A × Plane => H (a p.1,p.2)) :=
    hH.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  have hh := MovingL1CarrierIntegral.continuous_weighted hD μ hμ hμc hs
    (fun t y => H (a t,y)) hF
  have he (t : A) : (fun y => μ t y • H (a t,y)) =ᵐ[volume]
      (fun y => μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) := by
    filter_upwards [hTube t] with y hy
    by_cases hz : μ t y=0
    · ext v w
      simp [hz]
    · rw [heH _ (hy hz),KernelSecondDifference.fderiv_fderiv_kernel (hgap (hy hz))]
  have hi (t : A) := (hh.1 t).congr (he t)
  have hIc : Continuous (fun t => ∫ y : Plane, μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) :=
    hh.2.congr (fun t => integral_congr_ae (he t))
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have hDcanonical (t : A) : HasFDerivAt (fderiv ℝ (canonicalVelocity (μ t)))
      (∫ y : Plane, μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) (a t) := by
    have hsep : ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → d ≤ ‖a t-y‖ :=
      (hTube t).mono fun y hy hn => hKd (a t,y) (hy hn)
    have hdK := OffSourceKernelSecondDerivative.hasFDerivAt_fderiv
      (memLp_one_iff_integrable.mp (hμ t)) aemeasurable_id hd hsep
    let C : (Plane →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
      (ContinuousLinearMap.compL ℝ Plane Plane (Plane →L[ℝ] Plane)) antiLinearMap
    have hCeq : (∫ y : Plane, μ t y • secondOperator (a t-y)) =
        antiLinearMap.comp (∫ y : Plane, μ t y • antiLinear (2*Complex.I/(star (a t-y))^3)) := by
      simpa only [map_smul,C,secondOperator] using! (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (E := Plane →L[ℝ] Plane) (Fₗ := Plane →L[ℝ] (Plane →L[ℝ] Plane)) C hdK.1)
    have hRow : (fun y : Plane => μ t y • (fderiv ℝ (fderiv ℝ kernel) (a t-y))) =ᵐ[volume]
        (fun y : Plane => μ t y • secondOperator (a t-y)) := by
      filter_upwards [hTube t] with y hy
      by_cases hz : μ t y=0
      · ext v w
        simp [hz]
      · rw [KernelSecondDifference.fderiv_fderiv_kernel (hgap (hy hz))]
    rw [integral_congr_ae hRow,hCeq]
    exact hdK.2
  refine ⟨hi,hDcanonical,?_⟩
  exact hIc.congr (fun t => (hDcanonical t).fderiv.symm)

end EulerLean.Patch.OffSourceHessianContinuity
