import EulerLean.Euler.PrescribedPatchMoments
import EulerLean.Euler.L2DivCurlRigidity

/-!
# The actual global-L2 relative-velocity time primitive

Source PDF86–87. The two actual transported bounded compact densities
have the SAME initial datum and the SAME smooth compact exterior. Their
literal normalized relative vorticity flux F has continuous L2 classes.
The genuine bounded operator gives G=-(2*pi)*correction(F), with actual
Bochner integrability before every time integral.

For every compact smooth scalar test, physical canonical curl is 2*pi
times the actual density. The genuine scalar endpoint transport identity
therefore gives the tested curl of w(t) equal to that of integral_0^t G.
Both actual L2 fields have zero weak divergence. Continuous L2 testing
functionals commute with the time integral only AFTER its integrability
is established. Actual whole-plane L2 div-curl rigidity then identifies
the classes themselves at EVERY closed time, including zero and one.

The final theorem DERIVES both L2 paths and the primitive from actual
flows, exact SAME-data transport, joint density AE measurability and the
smooth compact exterior. No time derivative, weak equation, vector FTC,
relative-L2 path, circulation, current carrier or desired identity is an
input. Individual self velocities need not be L2, and no curl-free
exterior is assumed. Energy testing and the source Osgood uniqueness
argument remain separate. Physical interval is [0,1].
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchRelativePrimitive
open Set Filter MeasureTheory CanonicalDivL2 CanonicalDivWeakCurl PrescribedPatchWeakTransport
open scoped ENNReal Topology

def divTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    VectorL2 →L[ℝ] ℝ := testPair (fderiv ℝ ψ)
      ((hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ))

def curlTest {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    VectorL2 →L[ℝ] ℝ := (divTest hψ hc).comp rotate

theorem divTest_integral {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (f : VectorL2) :
    divTest hψ hc f = ∫ x, fderiv ℝ ψ x (f x) := testPair_eq_integral _ _ _

theorem curlTest_integral {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (f : VectorL2) :
    curlTest hψ hc f = ∫ x, fderiv ℝ ψ x (perp (f x)) := by
  rw [curlTest,ContinuousLinearMap.comp_apply,divTest_integral]
  apply integral_congr_ae
  filter_upwards [rotate_ae f] with x hx
  rw [hx]

theorem correction_tests {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (f : VectorL2) :
    divTest hψ hc (correction f) = 0 ∧ curlTest hψ hc (correction f) = -divTest hψ hc f :=
  class_test_identities f hψ hc _

theorem class_ext (f g : VectorL2)
    (hdiv : ∀ ψ : Plane → ℝ, ∀ hψ : ContDiff ℝ (⊤ : ℕ∞) ψ, ∀ hc : HasCompactSupport ψ,
      divTest hψ hc f = divTest hψ hc g)
    (hcurl : ∀ ψ : Plane → ℝ, ∀ hψ : ContDiff ℝ (⊤ : ℕ∞) ψ, ∀ hc : HasCompactSupport ψ,
      curlTest hψ hc f = curlTest hψ hc g) : f=g := by
  apply Lp.ext
  apply L2DivCurlRigidity.ae_eq_of_tests (Lp.memLp f) (Lp.memLp g)
  · intro ψ hψ hc
    simpa only [divTest_integral] using hdiv ψ hψ hc
  · intro ψ hψ hc
    simpa only [curlTest_integral] using hcurl ψ hψ hc

theorem divTest_toLp {f : Plane → Plane} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    divTest hψ hc (hf.toLp f) = ∫ x, fderiv ℝ ψ x (f x) := by
  rw [divTest_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem curlTest_toLp {f : Plane → Plane} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    curlTest hψ hc (hf.toLp f) = ∫ x, fderiv ℝ ψ x (perp (f x)) := by
  rw [curlTest_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem relative_tests {ω₁ ω₂ : Plane → ℝ}
    (h₁1 : MemLp ω₁ 1 volume) (h₁T : MemLp ω₁ ⊤ volume)
    (h₂1 : MemLp ω₂ 1 volume) (h₂T : MemLp ω₂ ⊤ volume)
    (hw : MemLp (fun x => canonicalVelocity ω₁ x-canonicalVelocity ω₂ x) 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    divTest hψ hc (hw.toLp _) = 0 ∧ curlTest hψ hc (hw.toLp _) =
      2*Real.pi * ∫ x, (ω₁ x-ω₂ x)*ψ x := by
  have h₁3 : MemLp ω₁ 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h₁1 h₁T (by norm_num : (1 : ℝ)≤3)
  have h₂3 : MemLp ω₂ 3 volume := by
    simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top h₂1 h₂T (by norm_num : (1 : ℝ)≤3)
  have hc₁ : ∀ᵐ x ∂volume, Integrable (fun y => ω₁ y • kernel (x-y)) volume ∧
      canonicalVelocity ω₁ x=∫ y, ω₁ y • kernel (x-y) :=
    Eventually.of_forall fun x => ⟨integrable_vorticity_smul_kernel h₁1 h₁3 x,rfl⟩
  have hc₂ : ∀ᵐ x ∂volume, Integrable (fun y => ω₂ y • kernel (x-y)) volume ∧
      canonicalVelocity ω₂ x=∫ y, ω₂ y • kernel (x-y) :=
    Eventually.of_forall fun x => ⟨integrable_vorticity_smul_kernel h₂1 h₂3 x,rfl⟩
  have hd₁ := canonical_spatial_distributionally_divergenceFree h₁1 hc₁ hψ hc
  have hd₂ := canonical_spatial_distributionally_divergenceFree h₂1 hc₂ hψ hc
  have hk₁ := canonical_spatial_distributional_curl h₁1 hc₁ hψ hc
  have hk₂ := canonical_spatial_distributional_curl h₂1 hc₂ hψ hc
  constructor
  · rw [divTest_toLp]
    simp only [map_sub]
    rw [integral_sub hd₁.1 hd₂.1,hd₁.2,hd₂.2,sub_self]
  · rw [curlTest_toLp]
    have hperp (a b : Plane) : perp (a-b) = perp a-perp b := by simp only [perp,mul_sub]
    simp only [hperp,map_sub,sub_mul]
    rw [integral_sub hk₁.1 hk₂.1,hk₁.2.2,hk₂.2.2,integral_sub hk₁.2.1 hk₂.2.1]
    ring

theorem rhs_tests {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (t : Icc (0 : ℝ) 1)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    divTest hψ hc (PrescribedPatchFlux.rhsClass hF t) = 0 ∧
      curlTest hψ hc (PrescribedPatchFlux.rhsClass hF t) = 2*Real.pi * ∫ x, fderiv ℝ ψ x (F t x) := by
  have hh := correction_tests hψ hc ((hF.memLp t t.2).toLp (F t))
  constructor
  · simp only [PrescribedPatchFlux.rhsClass,map_smul,smul_eq_mul,hh.1,mul_zero]
  · rw [PrescribedPatchFlux.rhsClass,map_smul,hh.2,divTest_toLp]
    simp only [smul_eq_mul]
    ring

theorem primitive_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) WeakEquation.spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) WeakEquation.spacetimeVolume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    ∃ (hF : StrongLpPath
        (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)))
        2 (by norm_num) volume)
      (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume),
      ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        (hw.memLp t ht).toLp (fun x => canonicalVelocity (ω₁ t) x-canonicalVelocity (ω₂ t) x) =
          ∫ s in 0..t, PrescribedPatchFlux.rhsClass hF (projIcc 0 1 zero_le_one s) := by
  have hF := PrescribedPatchFlux.regularity_of_flows hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hV hcV
  have hw := (PrescribedPatchL2Path.relative_strongLp_two hflow₁ hflow₂
    htransport₁ htransport₂ h1 hTop hc hV hcV).1
  refine ⟨hF,hw,?_⟩
  intro t ht
  have h₁1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1 := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T := (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  have hGI := PrescribedPatchFlux.intervalIntegrable_rhsClass hF 0 t
  apply class_ext
  · intro ψ hψ hcψ
    rw [←(divTest hψ hcψ).intervalIntegral_comp_comm hGI]
    have hzero (s : ℝ) : divTest hψ hcψ
        (PrescribedPatchFlux.rhsClass hF (projIcc 0 1 zero_le_one s)) = 0 :=
      (rhs_tests hF _ hψ hcψ).1
    simp_rw [hzero]
    rw [intervalIntegral.integral_zero]
    exact (relative_tests h₁1 h₁T h₂1 h₂T (hw.memLp t ht) hψ hcψ).1
  · intro ψ hψ hcψ
    rw [←(curlTest hψ hcψ).intervalIntegral_comp_comm hGI,
      (relative_tests h₁1 h₁T h₂1 h₂T (hw.memLp t ht) hψ hcψ).2]
    have hm := PrescribedPatchMoments.relative_moment hflow₁ hflow₂ htransport₁ htransport₂
      h1 hTop hc hω₁ hω₂ hV hcV hψ hcψ
    calc
      _ = 2*Real.pi * ∫ s in 0..t, ∫ x, fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s) (fun y => V (s,y)) x) :=
        congrArg (fun a => 2*Real.pi*a) (hm.2 t ht).2
      _ = ∫ s in 0..t, 2*Real.pi * ∫ x, fderiv ℝ ψ x
          (RelativeCorrectedCurl.transportFlux (ω₁ s) (ω₂ s) (fun y => V (s,y)) x) :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hst := uIcc_subset_Icc ⟨le_rfl,zero_le_one⟩ ht hs
        simpa only [projIcc_of_mem zero_le_one hst] using (rhs_tests hF ⟨s,hst⟩ hψ hcψ).2.symm

end EulerLean.Euler.PrescribedPatchRelativePrimitive
