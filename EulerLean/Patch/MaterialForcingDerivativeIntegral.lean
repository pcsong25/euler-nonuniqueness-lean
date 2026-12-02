/-
True interval integrability for the original material forcing derivatives
and corrected remainder, source PDF87. Genuine weighted derivative sums
bound each original forcing derivative before primary derivative
measurability and dominated interval integration. The actual circular
inverse preserves this integrability by its literal fixed multipliers.
On a compact interior interval, original contour C1 plus actual forcing
jets identify the corrected derivative with integrable actual rows.
Only afterward does the proved corrected equation give q=deriv(z)-Lz
and genuine remainder integrability. No q-integrability, norm rate,
finite/infinite energy inequality or endpoint contour jet is assumed.
The equation and forcing jets are explicit intermediate conclusions of
MaterialCorrectedDynamics/MaterialDiskForcingTime, not final PDE inputs.
-/
import EulerLean.Patch.MaterialCorrectedDynamics

noncomputable section
namespace EulerLean.Patch.MaterialForcingDerivativeIntegral
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology

theorem derivative_intervalIntegrable {η T σ M a b:ℝ}
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight σ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm σ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (m:ℤ):
    IntervalIntegrable (fun s=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) volume a b := by
  have hbound (s:ℝ) (hs:s∈uIcc a b):
      ‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖≤M/weight σ 1 m:=by
    have hh:=(hJets s (hsub hs)).2.1.le_tsum m
      (fun j _=>mul_nonneg (weight_pos σ 1 j).le (norm_nonneg _))
    apply (le_div_iff₀ (weight_pos σ 1 m)).mpr
    rw [mul_comm]
    exact hh.trans (hJets s (hsub hs)).2.2
  apply (intervalIntegrable_const (a:=a) (b:=b) (c:=M/weight σ 1 m)).mono_fun
    (aestronglyMeasurable_deriv _ _)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  exact (hbound s (uIoc_subset_uIcc hs)).trans (le_abs_self _)

theorem inverse_derivative_intervalIntegrable {η T σ M a b:ℝ}
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight σ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm σ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (ε:ℝ) (m:ℤ):
    IntervalIntegrable (fun s=>inverse ε (fun j=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t j) s) m)
      volume a b := by
  by_cases hm:2≤|(m:ℝ)|
  · simpa only [inverse,if_pos hm,div_eq_mul_inv] using
      (derivative_intervalIntegrable hJets hsub m).mul_const ((frequency ε m)⁻¹)
  · simpa only [inverse,if_neg hm] using (intervalIntegrable_const (c:=(0:ℂ)))

theorem corrected_derivative_intervalIntegrable {ρ η ε T M a b:ℝ}
    {g:ℝ→Space ℤ} (hg:ContDiffOn ℝ 1 g (Ioo 0 T))
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight ρ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm ρ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (m:ℤ):
    IntervalIntegrable (deriv (fun t=>MaterialCorrectedDynamics.state ρ η ε g V μ t m)) volume a b := by
  let x:ℝ→ℂ:=fun t=>coefficients (weight ρ 1) (g t) m
  have hx:ContDiffOn ℝ 1 x (Ioo 0 T):=
    ((coefficientCLM (weight ρ 1) m).restrictScalars ℝ).contDiff.comp_contDiffOn hg
  have hI:IntervalIntegrable (deriv x) volume a b:=
    ((hx.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub).intervalIntegrable
  have hi:=inverse_derivative_intervalIntegrable hJets hsub ε m
  apply (hI.add hi).congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hsT:=hsub (uIoc_subset_uIcc hs)
  have hDx:HasDerivAt x (deriv x s) s:=
    ((hx.differentiableOn (by norm_num) s hsT).differentiableAt (isOpen_Ioo.mem_nhds hsT)).hasDerivAt
  have hDi:=CircularForcingCorrection.hasDerivAt_inverse ε (fun j=>((hJets s hsT).1 j).hasDerivAt) m
  exact (hDx.add hDi).deriv.symm

theorem remainder_intervalIntegrable {ρ η ε T M a b:ℝ} (hρ:0≤ρ) (hT:0<T) (hM:0≤M)
    {g:ℝ→Space ℤ} {c:ℝ→Plane} (hg:ContDiffOn ℝ 1 g (Ioo 0 T))
    {μ:ℝ→Plane→ℝ} {V:ℝ→Plane→Plane}
    (hc:∀m:ℤ,ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T))
    (hJets:∀s∈Ioo (0:ℝ) T,
      (∀m:ℤ,DifferentiableAt ℝ (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s) ∧
      Summable (fun m=>weight ρ 1 m*‖deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s‖) ∧
      wienerNorm ρ 1 (fun m=>deriv (fun t=>MaterialDiskForcingTime.forcing η V μ t m) s)≤M)
    (hEq:∀s∈Ioo (0:ℝ) T,∀m:ℤ,HasDerivAt (fun t=>MaterialCorrectedDynamics.state ρ η ε g V μ t m)
      (diagonal ε (MaterialCorrectedDynamics.state ρ η ε g V μ s) m+
        MaterialCorrectedDynamics.remainder hρ η ε g c V μ s m) s)
    (hsub:uIcc a b⊆Ioo (0:ℝ) T) (m:ℤ):
    IntervalIntegrable (fun s=>MaterialCorrectedDynamics.remainder hρ η ε g c V μ s m) volume a b := by
  have hDI:=corrected_derivative_intervalIntegrable (ε:=ε) hg hJets hsub m
  have hAC:=MaterialForcingAC.corrected_coefficient_ac (ε:=ε) hT hM hg hc hJets hsub m
  have hZI:IntervalIntegrable (fun s=>MaterialCorrectedDynamics.state ρ η ε g V μ s m) volume a b:=
    hAC.continuousOn.intervalIntegrable
  have hLI:IntervalIntegrable (fun s=>diagonal ε (MaterialCorrectedDynamics.state ρ η ε g V μ s) m) volume a b:=
    hZI.const_mul (frequency ε m)
  apply (hDI.sub hLI).congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [(hEq s (hsub (uIoc_subset_uIcc hs)) m).deriv]
  simp only [add_sub_cancel_left]

end EulerLean.Patch.MaterialForcingDerivativeIntegral
