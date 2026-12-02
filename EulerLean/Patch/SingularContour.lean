import EulerLean.Patch.RadialChordLog

/-!
# The actual singular radial-patch contour formula (7.11)

Source: original PDF p.82. The density is the LITERAL constant sigma/pi
on the actual measurable positive radial domain. Boundedness of that
domain proves true L1 and Linfinity membership before any singular kernel
integral. The existing whole-plane uniform regularized-velocity theorem
converges to the SAME canonical convolution. The genuine stationary
boundary-log dominated convergence then passes the proved fixed-epsilon
Green formula to the actual singular contour identity at EVERY boundary
angle, with source sign -sigma/pi.

Both the singular weighted kernel row and singular tangent-log boundary
row are genuinely integrable. Periodicity of the actual curve and its
actual derivative (by derivative uniqueness) gives the literal source
interval 0..2*pi. No boundary/PDE identity, circulation shortcut, assumed
Abel limit or moving-pole majorant is used. The formula does not require
an area constraint; the source area/centroid chart and nonlinear contour
evolution remain separate obligations, as does full Lemma3.4.
-/

noncomputable section
namespace EulerLean.Patch.SingularContour
open Set Filter MeasureTheory Metric EulerLean.Euler LogPotentialGradient
open scoped Interval Topology ENNReal

theorem memLp_patch (σ : ℝ) {R : ℝ → ℝ} (hR : Continuous R) (p : ℝ≥0∞) :
    MemLp ((RadialDomain.domain R).indicator (fun _ => σ / Real.pi)) p volume := by
  obtain ⟨M, hM⟩ := RadialDomain.domain_subset_closedBall hR
  have hfin : (volume : Measure Plane) (RadialDomain.domain R) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Plane) M).measure_lt_top.ne (measure_mono hM)
  exact memLp_indicator_const p (RadialDomain.measurableSet_domain hR) _ (Or.inr hfin)

theorem canonicalVelocity_patch_eq_boundary (σ : ℝ) {R : ℝ → ℝ}
    (hR : ContDiff ℝ 1 R) (hpos : ∀ θ, 0 < R θ) (hclose : R Real.pi = R (-Real.pi)) (θ : ℝ) :
    Integrable (fun y => (RadialDomain.domain R).indicator (fun _ => σ / Real.pi) y •
      EulerLean.kernel (RadialDomain.contour R θ - y)) volume ∧
    IntervalIntegrable (fun β => Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ •
      deriv (RadialDomain.contour R) β) volume (-Real.pi) Real.pi ∧
    canonicalVelocity ((RadialDomain.domain R).indicator (fun _ => σ / Real.pi)) (RadialDomain.contour R θ) =
      -(σ / Real.pi) • (∫ β in -Real.pi..Real.pi,
        Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ • deriv (RadialDomain.contour R) β) := by
  let ω : Plane → ℝ := (RadialDomain.domain R).indicator (fun _ => σ / Real.pi)
  have h1 : MemLp ω 1 volume := memLp_patch σ hR.continuous 1
  have hTop : MemLp ω ⊤ volume := memLp_patch σ hR.continuous ⊤
  refine ⟨integrable_vorticity_smul_kernel_of_memLp_one_top h1 hTop _,
    RadialChordLog.intervalIntegrable_boundary hR hpos θ, ?_⟩
  have hleft := (LogKernelRegularization.tendstoUniformly_velocity_one_div h1 hTop).tendsto_at
    (RadialDomain.contour R θ)
  have hright := (tendsto_const_nhds : Tendsto (fun _ : ℕ => -(σ / Real.pi)) atTop
    (𝓝 (-(σ / Real.pi)))).smul
    (RadialChordLog.tendsto_boundary_integral hR hpos θ
      (fun n : ℕ => by positivity : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have heq : (fun n : ℕ => LogKernelRegularization.velocity (1 / ((n : ℝ) + 1)) ω
      (RadialDomain.contour R θ)) =
      (fun n : ℕ => -(σ / Real.pi) • (∫ β in -Real.pi..Real.pi,
        regularizedLog (1 / ((n : ℝ) + 1)) (RadialDomain.contour R θ - RadialDomain.contour R β) •
          deriv (RadialDomain.contour R) β)) := by
    funext n
    exact (RegularizedContour.velocity_patch_eq_boundary σ (by positivity) hR hpos hclose _).2
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem periodic_contour {R : ℝ → ℝ} (hper : Function.Periodic R (2 * Real.pi)) :
    Function.Periodic (RadialDomain.contour R) (2 * Real.pi) := by
  intro β
  simp only [RadialDomain.contour, hper β,
    ← DiskVelocity.circleMap_eq_kernelCircle]
  rw [periodic_circleMap]

theorem periodic_deriv_contour {R : ℝ → ℝ} (hR : ContDiff ℝ 1 R)
    (hper : Function.Periodic R (2 * Real.pi)) :
    Function.Periodic (deriv (RadialDomain.contour R)) (2 * Real.pi) := by
  have hcZ := RadialDomain.contDiff_contour hR
  have hz := periodic_contour hper
  have heq : (fun β => RadialDomain.contour R (β + 2 * Real.pi)) = RadialDomain.contour R := funext hz
  intro β
  have hd := (((hcZ.differentiable (by norm_num)) (β + 2 * Real.pi)).hasDerivAt).scomp β
    ((hasDerivAt_id β).add_const (2 * Real.pi))
  simp only [one_smul, Function.comp_def, id_eq] at hd
  rw [heq] at hd
  exact hd.unique (((hcZ.differentiable (by norm_num)) β).hasDerivAt)

theorem canonicalVelocity_patch_eq_boundary_source (σ : ℝ) {R : ℝ → ℝ}
    (hR : ContDiff ℝ 1 R) (hpos : ∀ θ, 0 < R θ)
    (hper : Function.Periodic R (2 * Real.pi)) (θ : ℝ) :
    Integrable (fun y => (RadialDomain.domain R).indicator (fun _ => σ / Real.pi) y •
      EulerLean.kernel (RadialDomain.contour R θ - y)) volume ∧
    IntervalIntegrable (fun β => Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ •
      deriv (RadialDomain.contour R) β) volume 0 (2 * Real.pi) ∧
    canonicalVelocity ((RadialDomain.domain R).indicator (fun _ => σ / Real.pi)) (RadialDomain.contour R θ) =
      -(σ / Real.pi) • (∫ β in 0..2 * Real.pi,
        Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ • deriv (RadialDomain.contour R) β) := by
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hclose : R Real.pi = R (-Real.pi) := by simpa only [hπ] using hper (-Real.pi)
  have hold := canonicalVelocity_patch_eq_boundary σ hR hpos hclose θ
  have hf : Function.Periodic (fun β =>
      Real.log ‖RadialDomain.contour R θ - RadialDomain.contour R β‖ •
        deriv (RadialDomain.contour R) β) (2 * Real.pi) := by
    intro β
    dsimp only
    rw [periodic_contour hper β, periodic_deriv_contour hR hper β]
  have hshift := hf.intervalIntegral_add_eq (-Real.pi) 0
  rw [hπ, zero_add] at hshift
  refine ⟨hold.1, ?_, ?_⟩
  · exact hf.intervalIntegrable Real.two_pi_pos.ne' (t := -Real.pi)
      (by simpa only [hπ] using hold.2.1) _ _
  · exact hold.2.2.trans (congrArg (fun z : Plane => -(σ / Real.pi) • z) hshift)

end EulerLean.Patch.SingularContour
