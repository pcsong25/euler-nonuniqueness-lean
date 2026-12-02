import EulerLean.Patch.TwoCenterMaterialVelocityHessianDifference
import EulerLean.Patch.CanonicalPairCompanionMaterialBoundC1

/-! Sharp neutral companion spatial powers on actual probability sources.
The same constant operator is subtracted before the two unit masses cancel. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceNeutralCompanionSharp
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

def field (Γ : ℝ) (μ : Fin 2 → Plane → ℝ) (x : Plane) : Plane :=
  Γ • (canonicalVelocity (μ 0) x-canonicalVelocity (μ 1) x)

private theorem average_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} (hμ : Integrable μ volume)
    (hpos : ∀ᵐ y ∂(volume : Measure Plane),0≤μ y) (hmass : (∫ y,μ y)=1)
    {F : Plane → E} (hF : Integrable (fun y=>μ y • F y) volume) (c : E) {M : ℝ}
    (hBound : ∀ᵐ y ∂(volume : Measure Plane),μ y≠0 → ‖F y-c‖≤M) :
    ‖(∫ y,μ y • F y)-c‖≤M := by
  have hC:=hμ.smul_const c
  have he : (∫ y,μ y • (F y-c))=(∫ y,μ y • F y)-c := by
    simp_rw [smul_sub]
    rw [integral_sub hF hC,integral_smul_const,hmass,one_smul]
  rw [←he]
  have hb : ∀ᵐ y ∂(volume : Measure Plane),‖μ y • (F y-c)‖≤μ y*M := by
    filter_upwards [hpos,hBound] with y hy hby
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy]
    by_cases hz : μ y=0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (hby hz) hy
  simpa only [integral_mul_const,hmass,one_mul] using norm_integral_le_of_norm_le (hμ.mul_const M) hb

private theorem sub_le {E : Type*} [SeminormedAddCommGroup E] {a b c : E} {M : ℝ}
    (ha : ‖a-c‖≤M) (hb : ‖b-c‖≤M) : ‖a-b‖≤2*M := by
  have hh:=norm_sub_le_norm_sub_add_norm_sub a c b
  rw [norm_sub_rev c b] at hh
  linarith only [hh,ha,hb]

/-- The genuine ambient field and both derivative orders, without a point-source
replacement. The carrier and whole-ball clearance are physical geometry. -/
theorem spatial {Γ r ell : ℝ} (hΓ : 0≤Γ) (hr : 0≤r) (hell : 0<ell)
    (μ : Fin 2 → Plane → ℝ) (h1 : ∀ i,Integrable (μ i) volume)
    (hpos : ∀ i,∀ᵐ y ∂(volume : Measure Plane),0≤μ i y)
    (hmass : ∀ i,(∫ y,μ i y)=1) (b x : Plane)
    (hcar : ∀ i,∀ᵐ y ∂(volume : Measure Plane),y∉Metric.closedBall b r → μ i y=0)
    (hgap : ∀ y∈Metric.closedBall b r,ell≤‖x-y‖) :
    HasFDerivAt (field Γ μ) (fderiv ℝ (field Γ μ) x) x ∧
    HasFDerivAt (fderiv ℝ (field Γ μ)) (fderiv ℝ (fderiv ℝ (field Γ μ)) x) x ∧
    ‖field Γ μ x‖≤2*Γ*r/ell^2 ∧
    ‖fderiv ℝ (field Γ μ) x‖≤4*Γ*r/ell^3 ∧
    ‖fderiv ℝ (fderiv ℝ (field Γ μ)) x‖≤12*Γ*r/ell^4 := by
  have hx : ell≤‖x-b‖:=hgap b (Metric.mem_closedBall_self hr)
  have hs (i : Fin 2) : ∀ᵐ y ∂(volume : Measure Plane),μ i y≠0 → ell≤‖x-y‖ := by
    filter_upwards [hcar i] with y hy hn
    exact hgap y (by_contra fun hout=>hn (hy hout))
  have hd (i : Fin 2):=HierarchyExteriorGradient.canonical_gradient_bound (h1 i) (hpos i) (hmass i) hell (hs i)
  have hh (i : Fin 2):=TwoCenterMaterialVelocityHessianDifference.same_source_hessian_bound
    (h1 i) (hpos i) (hmass i) hell (hs i) (hs i)
  have hFD (i : Fin 2) := (hd i).2.2.1
  have hHD (i : Fin 2) := (hh i).2.2.2.1
  have hFDG : HasFDerivAt (field Γ μ)
      (Γ • (fderiv ℝ (canonicalVelocity (μ 0)) x-fderiv ℝ (canonicalVelocity (μ 1)) x)) x :=
    (hFD 0).differentiableAt.hasFDerivAt.sub (hFD 1).differentiableAt.hasFDerivAt |>.const_smul Γ
  have hGerm : (fun z=>Γ • (fderiv ℝ (canonicalVelocity (μ 0)) z-fderiv ℝ (canonicalVelocity (μ 1)) z))
      =ᶠ[𝓝 x] fderiv ℝ (field Γ μ) := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hell)] with z hz
    have hz' : ‖x-z‖<ell/2:=by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have hdz (i : Fin 2) : DifferentiableAt ℝ (canonicalVelocity (μ i)) z := by
      have hsz : ∀ᵐ y ∂(volume : Measure Plane),μ i y≠0 → ell/2≤‖z-y‖ := by
        filter_upwards [hs i] with y hy hn
        linarith only [hy hn,hz',norm_sub_le_norm_sub_add_norm_sub x z y]
      exact (OffSourceKernelIntegral.hasFDerivAt (h1 i) aemeasurable_id (half_pos hell) hsz).2.2.differentiableAt
    exact ((hdz 0).hasFDerivAt.sub (hdz 1).hasFDerivAt |>.const_smul Γ).fderiv.symm
  have hHDF : HasFDerivAt (fderiv ℝ (field Γ μ))
      (Γ • (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ 0))) x-
        fderiv ℝ (fderiv ℝ (canonicalVelocity (μ 1))) x)) x :=
    ((hHD 0).differentiableAt.hasFDerivAt.sub (hHD 1).differentiableAt.hasFDerivAt |>.const_smul Γ).congr_of_eventuallyEq hGerm.symm
  have hNear (i : Fin 2) :
      ‖canonicalVelocity (μ i) x-kernel (x-b)‖≤r/ell^2 ∧
      ‖fderiv ℝ (canonicalVelocity (μ i)) x-gradient (x-b)‖≤2*r/ell^3 ∧
      ‖fderiv ℝ (fderiv ℝ (canonicalVelocity (μ i))) x-secondOperator (x-b)‖≤6*r/ell^4 := by
    have hp : ∀ᵐ y ∂(volume : Measure Plane),μ i y≠0 →
        y∈Metric.closedBall b r := (hcar i).mono fun y hy hn=>by_contra fun hout=>hn (hy hout)
    have hb : ∀ᵐ y ∂(volume : Measure Plane),μ i y≠0 → ‖y-b‖≤r :=
      hp.mono fun y hy hn=>by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy hn
    refine ⟨?_,?_,?_⟩
    · apply average_sub (h1 i) (hpos i) (hmass i) (hd i).1 (kernel (x-b))
      filter_upwards [hs i,hb] with y hy hby hn
      have he : (x-y)-(x-b)=-(y-b):=by abel
      simpa only [he,norm_neg] using (norm_kernel_sub_le hell (hy hn) hx).trans
        (div_le_div_of_nonneg_right (by simpa only [he,norm_neg] using hby hn) (sq_nonneg ell))
    · rw [(hFD i).fderiv]
      apply average_sub (h1 i) (hpos i) (hmass i) (hd i).2.1 (gradient (x-b))
      filter_upwards [hs i,hb] with y hy hby hn
      have he : (x-y)-(x-b)=-(y-b):=by abel
      have hu:=TwoCenterMaterialGradientDifference.kernel_gradient_bound hell (hy hn) hx
      rw [he,norm_neg] at hu
      exact hu.trans ((mul_le_mul_of_nonneg_left (hby hn) (by positivity)).trans_eq (by ring))
    · rw [(hHD i).fderiv]
      apply average_sub (h1 i) (hpos i) (hmass i) (hh i).1 (secondOperator (x-b))
      filter_upwards [hs i,hb] with y hy hby hn
      have he : (x-y)-(x-b)=-(y-b):=by abel
      have hu:=KernelSecondDifference.norm_secondOperator_sub_le hell (hy hn) hx
      rw [he,norm_neg] at hu
      exact hu.trans ((mul_le_mul_of_nonneg_left (hby hn) (by positivity)).trans_eq (by ring))
  refine ⟨hFDG.differentiableAt.hasFDerivAt,hHDF.differentiableAt.hasFDerivAt,?_,?_,?_⟩
  · rw [field,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left (sub_le (hNear 0).1 (hNear 1).1) hΓ).trans_eq (by ring)
  · rw [hFDG.fderiv,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left (sub_le (hNear 0).2.1 (hNear 1).2.1) hΓ).trans_eq (by ring)
  · rw [hHDF.fderiv,norm_smul,Real.norm_of_nonneg hΓ]
    exact (mul_le_mul_of_nonneg_left (sub_le (hNear 0).2.2 (hNear 1).2.2) hΓ).trans_eq (by ring)

/-- On actual companion cores, the true pair length and midpoint separation
supply the whole receiving neighborhood. No derivative cap is an input. -/
theorem pair_neighborhood {Γ d ell : ℝ} (hΓ : 0≤Γ) (hd : 0<d) (hfar : 4*d≤ell)
    (μ : Fin 2 → Plane → ℝ) (h1 : ∀ i,Integrable (μ i) volume)
    (hpos : ∀ i,∀ᵐ y ∂(volume : Measure Plane),0≤μ i y)
    (hmass : ∀ i,(∫ y,μ i y)=1)
    (hcar : ∀ i,∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (CorrectedEnergyStatic.center (μ i)) (d/4) → μ i y=0)
    (hpair : ‖CorrectedEnergyStatic.center (μ 0)-CorrectedEnergyStatic.center (μ 1)‖≤2*d)
    (b x : Plane)
    (hmid : ell≤‖b-(CorrectedEnergyStatic.center (μ 0)+CorrectedEnergyStatic.center (μ 1))/2‖)
    (hx : x∈Metric.closedBall b (5*d/4)) :
    HasFDerivAt (field Γ μ) (fderiv ℝ (field Γ μ) x) x ∧
    HasFDerivAt (fderiv ℝ (field Γ μ)) (fderiv ℝ (fderiv ℝ (field Γ μ)) x) x ∧
    ‖field Γ μ x‖≤40*Γ*d/ell^2 ∧
    ‖fderiv ℝ (field Γ μ) x‖≤320*Γ*d/ell^3 ∧
    ‖fderiv ℝ (fderiv ℝ (field Γ μ)) x‖≤3840*Γ*d/ell^4 := by
  let c:=fun i=>CorrectedEnergyStatic.center (μ i)
  let m:Plane:=(c 0+c 1)/2
  have hell : 0<ell:=by linarith only [hd,hfar]
  have hcent (i : Fin 2) : ‖c i-m‖≤d := by
    fin_cases i
    · change ‖c 0-m‖≤d
      have he : c 0-m=(c 0-c 1)/2:=by dsimp only [m];ring
      rw [he,norm_div]
      norm_num only [Complex.norm_two]
      exact (div_le_div_of_nonneg_right hpair (by norm_num)).trans_eq (by ring)
    · change ‖c 1-m‖≤d
      have he : c 1-m=-(c 0-c 1)/2:=by dsimp only [m];ring
      rw [he,norm_div,norm_neg]
      norm_num only [Complex.norm_two]
      exact (div_le_div_of_nonneg_right hpair (by norm_num)).trans_eq (by ring)
  have hwhole (i : Fin 2) : ∀ᵐ y ∂(volume : Measure Plane),y∉Metric.closedBall m (5*d/4) → μ i y=0 := by
    filter_upwards [hcar i] with y hy hout
    apply hy
    intro hin
    apply hout
    rw [Metric.mem_closedBall,dist_eq_norm] at hin ⊢
    have htri:=norm_sub_le_norm_sub_add_norm_sub y (c i) m
    linarith only [hin,htri,hcent i,hd]
  have hgap (y : Plane) (hy : y∈Metric.closedBall m (5*d/4)) : ell/4≤‖x-y‖ := by
    have htri:=dist_triangle4 b x y m
    rw [Metric.mem_closedBall,dist_eq_norm] at hx hy
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev b x] at htri
    change ell≤‖b-m‖ at hmid
    linarith only [htri,hx,hy,hmid,hfar,hd]
  obtain ⟨hD,hH,hV,hA,hB⟩:=spatial hΓ (by positivity : 0≤5*d/4) (by positivity : 0<ell/4) μ h1 hpos hmass m x hwhole hgap
  refine ⟨hD,hH,hV.trans_eq ?_,hA.trans_eq ?_,hB.trans_eq ?_⟩ <;> field_simp <;> ring

end EulerLean.Patch.SourceNeutralCompanionSharp
