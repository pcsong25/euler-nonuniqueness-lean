import EulerLean.Foundation.SpatialDerivativeProduct
import EulerLean.Patch.CompactScalarRegularity

/-!
# An actual compact scalar extension with continuous spatial derivatives

The local scalar is continuous in spacetime, spatially smooth on each
open spatial section, with ACTUAL spatial gradient and Hessian continuous.
A genuine smooth compact cutoff preserves exactly this regularity. The
first product identity is differentiated on a spatial neighborhood before
identifying the actual Hessian. Outside the cutoff carrier the scalar and
its actual derivatives vanish on neighborhoods, including boundary points.

Source PDF pp.30--32 and86: the SAME scalar is retained on an open
neighborhood of the compact tube, with its ACTUAL first and second spatial
derivatives. The constructed compact support supplies ONE common spatial
carrier for all times. No time derivative or joint time smoothness of the
original scalar, extension oracle or main PDE conclusion is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SpatialScalarCutoff
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem continuous_of_zero_off {F : Type*} [TopologicalSpace F] [Zero F]
    {S O : Set (ℝ × E)} (hS : IsOpen S) (hO : IsOpen O) (hcover : Sᶜ ⊆ O)
    {f : ℝ × E → F} (hf : ContinuousOn f S) (hz : EqOn f (fun _ => 0) O) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ S
  · exact (hf p hp).continuousAt (hS.mem_nhds hp)
  · apply continuousAt_const.congr
    filter_upwards [hO.mem_nhds (hcover hp)] with q hq
    exact (hz hq).symm

theorem properties {P χ : ℝ × E → ℝ} {S : Set (ℝ × E)} (hS : IsOpen S)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsupp : tsupport χ ⊆ S)
    (hP : ContinuousOn P S)
    (hSlice : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P (t,x)) {x | (t,x) ∈ S})
    (hD : ContinuousOn (fun p : ℝ × E => fderiv ℝ (fun x => P (p.1,x)) p.2) S)
    (hH : ContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) S) :
    let Pe (p : ℝ × E) := χ p*P p
    Continuous Pe ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Pe (t,x))) ∧
      Continuous (fun p : ℝ × E => fderiv ℝ (fun x => Pe (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2) := by
  let Pe (p : ℝ × E) := χ p*P p
  have hOpen (t : ℝ) : IsOpen {x : E | (t,x) ∈ S} :=
    hS.preimage (continuous_const.prodMk continuous_id)
  have hPs (p : ℝ × E) (hp : p ∈ S) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => P (p.1,x)) p.2 :=
    (hSlice p.1).contDiffAt ((hOpen p.1).mem_nhds hp)
  have hχs (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ (t,x)) :=
    hχ.comp (contDiff_const.prodMk contDiff_id)
  have hχD := SpatialDerivativeProduct.contDiff_spatial_fderiv hχ
  have hχH := SpatialDerivativeProduct.contDiff_spatial_fderiv hχD
  have hDf (p : ℝ × E) (_hp : p ∈ S) := (hχs p.1).differentiable (by simp) p.2
  have hDg (p : ℝ × E) (hp : p ∈ S) := (hPs p hp).differentiableAt (by simp)
  have hHf (p : ℝ × E) (_hp : p ∈ S) :=
    ((contDiff_infty_iff_fderiv.mp (hχs p.1)).2).differentiable (by simp) p.2
  have hHg (p : ℝ × E) (hp : p ∈ S) :=
    ((hPs p hp).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hC0 : ContinuousOn Pe S := hχ.continuous.continuousOn.mul hP
  have hC1 := SpatialDerivativeProduct.continuousOn_fderiv_mul hDf hDg
    hχ.continuous.continuousOn hP hχD.continuous.continuousOn hD
  have hC2 := SpatialDerivativeProduct.continuousOn_hessian_mul hS hDf hDg hHf hHg
    hχ.continuous.continuousOn hP hχD.continuous.continuousOn hD hχH.continuous.continuousOn hH
  let O := (tsupport χ)ᶜ
  have hO : IsOpen O := (isClosed_tsupport χ).isOpen_compl
  have hcover : Sᶜ ⊆ O := fun _ hp hc => hp (hsupp hc)
  have he : EqOn Pe (fun _ => 0) O := by
    intro p hp
    dsimp only [Pe]
    rw [image_eq_zero_of_notMem_tsupport hp,zero_mul]
  have heD := SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open hO he
  have heH := SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open hO heD
  have hzD : EqOn (fun p : ℝ × E => fderiv ℝ (fun x => Pe (p.1,x)) p.2) (fun _ => 0) O := by
    intro p hp
    simpa only [fderiv_const_apply] using heD hp
  have hzH : EqOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
      (fun _ => 0) O := by
    intro p hp
    simpa only [fderiv_const_apply] using heH hp
  refine ⟨continuous_of_zero_off hS hO hcover hC0 he,?_,
    continuous_of_zero_off hS hO hcover hC1 hzD,
    continuous_of_zero_off hS hO hcover hC2 hzH⟩
  intro t
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hp : (t,x) ∈ S
  · exact (hχs t).contDiffAt.mul (hPs (t,x) hp)
  · have hh : (fun y : E => Pe (t,y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (hcover hp))] with y hy
      exact he hy
    exact contDiffAt_const.congr_of_eventuallyEq hh

/-- The cutoff is constructed; no stream, derivative or carrier oracle is an input. -/
theorem exists_extension [FiniteDimensional ℝ E] {P : ℝ × E → ℝ} {K S : Set (ℝ × E)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hP : ContinuousOn P S)
    (hSlice : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P (t,x)) {x | (t,x) ∈ S})
    (hD : ContinuousOn (fun p : ℝ × E => fderiv ℝ (fun x => P (p.1,x)) p.2) S)
    (hH : ContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) S) :
    ∃ (Pe : ℝ × E → ℝ) (U : Set (ℝ × E)),
      Continuous Pe ∧ (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Pe (t,x))) ∧
      Continuous (fun p : ℝ × E => fderiv ℝ (fun x => Pe (p.1,x)) p.2) ∧
      Continuous (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2) ∧
      HasCompactSupport Pe ∧ tsupport Pe ⊆ S ∧ IsOpen U ∧ K ⊆ U ∧ U ⊆ S ∧ EqOn Pe P U ∧
      EqOn (fun p : ℝ × E => fderiv ℝ (fun x => Pe (p.1,x)) p.2)
        (fun p : ℝ × E => fderiv ℝ (fun x => P (p.1,x)) p.2) U ∧
      EqOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
        (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun x => P (p.1,x))) p.2) U ∧
      ∃ B : Set E, IsCompact B ∧ ∀ t x, x ∉ B → Pe (t,x)=0 := by
  obtain ⟨χ,U,hχ,hc,hχS,_,hU,hKU,hUS,hEq⟩ :=
    CompactScalarExtension.exists_smooth_cutoff hK hS hKS
  let Pe (p : ℝ × E) := χ p*P p
  have hReg := properties hS hχ hχS hP hSlice hD hH
  have he : EqOn Pe P U := by
    intro p hp
    dsimp only [Pe]
    rw [hEq hp,one_mul]
  have heD := SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open hU he
  have heH := SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open hU heD
  refine ⟨Pe,U,hReg.1,hReg.2.1,hReg.2.2.1,hReg.2.2.2,hc.mul_right,
    tsupport_mul_subset_left.trans hχS,hU,hKU,hUS,he,heD,heH,
    Prod.snd '' tsupport χ,hc.image continuous_snd,?_⟩
  intro t x hx
  have hz : (t,x) ∉ tsupport χ := fun hm => hx ⟨(t,x),hm,rfl⟩
  dsimp only [Pe]
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]

end EulerLean.Patch.SpatialScalarCutoff
