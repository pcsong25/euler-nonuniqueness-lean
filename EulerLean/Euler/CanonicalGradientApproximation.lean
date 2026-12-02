import EulerLean.Euler.CanonicalWeakGradient

/-!
# One genuine approximation of canonical velocity and its physical weak Jacobian

Source PDF pp.64 and 86, smoothing the actual relative convection. The
physical gradient operator is the already constructed origin-including
Riesz L2 operator, calibrated against true Frechet derivatives on smooth
compact sources. Actual L2 class linearity and the proved finite-q bound
therefore bound each gradient DIFFERENCE by the source Lq difference.
Membership is proved before every real seminorm is used.

The final theorem reuses the SAME actual smooth compact approximation
converging in both L1 and Lq. The actual canonical velocities converge
uniformly on the whole plane, while their ACTUAL Frechet derivatives
converge strongly in Lq to the genuine canonical weak Jacobian already
calibrated in CanonicalWeakGradient. No derivative, convergence, bounded
velocity sequence or approximation is supplied as a hypothesis.

The rough source needs only L1 intersection Lq, q>2. It need not be
bounded, compactly supported, neutral, or have a global L2 velocity.
No relative PDE, projection, energy estimate or uniqueness is claimed.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalGradientApproximation
open Set Filter MeasureTheory RieszGradientL2
open scoped ENNReal Topology

/-- Genuine bounded-linear action on actual L2 source classes. -/
theorem applyFunction_sub {f g : Plane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    applyFunction (hf.sub hg) = applyFunction hf - applyFunction hg := by
  exact operator.map_sub (hf.toLp f) (hg.toLp g)

/-- Quotient linearity is transferred to its actual spatial representatives only a.e. -/
theorem difference_ae {f g : Plane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (fun x => applyFunction hf x - applyFunction hg x) =ᵐ[volume]
      (applyFunction (hf.sub hg) : Plane → Plane →L[ℝ] Plane) := by
  rw [applyFunction_sub]
  exact (Lp.coeFn_sub (applyFunction hf) (applyFunction hg)).symm

/-- Smooth calibration and actual finite-q boundedness first give membership, then the norm estimate. -/
theorem smooth_gradient_difference_bound {q : ℝ} (hq : 2 < q)
    {ω ρ : Plane → ℝ} (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ) :
    let J := (applyFunction (SmoothL1LqApproximation.memLp_two hq hω1 hωq) : Plane → Plane →L[ℝ] Plane)
    MemLp (fun x => fderiv ℝ (canonicalVelocity ρ) x - J x) (ENNReal.ofReal q) volume ∧
      (eLpNorm (fun x => fderiv ℝ (canonicalVelocity ρ) x - J x) (ENNReal.ofReal q) volume).toReal ≤
        RieszLpBounds.finiteConstant q * (eLpNorm (ρ - ω) (ENNReal.ofReal q) volume).toReal := by
  let hω2 := SmoothL1LqApproximation.memLp_two hq hω1 hωq
  let hρ2 : MemLp ρ 2 volume := hρ.continuous.memLp_of_hasCompactSupport hcρ
  have hρq : MemLp ρ (ENNReal.ofReal q) volume := hρ.continuous.memLp_of_hasCompactSupport hcρ
  have hh := RieszLpBounds.operator_finite_bound (by linarith : 1 < q) (hρ2.sub hω2) (hρq.sub hωq)
  have he : (fun x => fderiv ℝ (canonicalVelocity ρ) x - applyFunction hω2 x) =ᵐ[volume]
      (applyFunction (hρ2.sub hω2) : Plane → Plane →L[ℝ] Plane) := by
    filter_upwards [difference_ae hρ2 hω2, applyFunction_smooth_ae hρ hcρ] with x hd hs
    rw [hs] at hd
    exact hd
  refine ⟨hh.1.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  exact hh.2

/-- ONE selected sequence gives both true endpoint density limits and actual velocity/gradient limits. -/
theorem exists_smooth_sequence {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume) :
    let J := (applyFunction (SmoothL1LqApproximation.memLp_two hq hω1 hωq) : Plane → Plane →L[ℝ] Plane)
    ∃ (g : ℕ → Plane → ℝ) (_hg1 : ∀ n, MemLp (g n) 1 volume)
      (_hgq : ∀ n, MemLp (g n) (ENNReal.ofReal q) volume),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      Tendsto (fun n => (eLpNorm (ω - g n) 1 volume).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (ω - g n) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) ∧
      TendstoUniformly (fun n => canonicalVelocity (g n)) (canonicalVelocity ω) atTop ∧
      (∀ n, MemLp (fun x => fderiv ℝ (canonicalVelocity (g n)) x - J x) (ENNReal.ofReal q) volume) ∧
      Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ (canonicalVelocity (g n)) x - J x)
        (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
  obtain ⟨g,hg1,hgq,hg2,hgs,hgc,hlim1,hlimq,hlim2⟩ :=
    SmoothL1LqApproximation.exists_smooth_sequence hq hω1 hωq
  have herr1 : Tendsto (fun n => (eLpNorm (g n - ω) 1 volume).toReal) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm] using hlim1
  have herrq : Tendsto (fun n => (eLpNorm (g n - ω) (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm] using hlimq
  refine ⟨g,hg1,hgq,hgs,hgc,hlim1,hlimq,?_,?_,?_⟩
  · exact tendstoUniformly_canonicalVelocity_of_strong_vorticity hq hg1 hgq hω1 hωq herr1 herrq
  · intro n
    exact (smooth_gradient_difference_bound hq hω1 hωq (hgs n) (hgc n)).1
  · apply squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun n => (smooth_gradient_difference_bound hq hω1 hωq (hgs n) (hgc n)).2)
    simpa only [mul_zero] using herrq.const_mul (RieszLpBounds.finiteConstant q)

end EulerLean.Euler.CanonicalGradientApproximation
