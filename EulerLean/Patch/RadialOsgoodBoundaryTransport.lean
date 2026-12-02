/-
Genuine boundary transport from a radial normal equation. The scalar
angular velocity, its continuity/speed/Osgood bounds and its pointwise
inverse flow are derived from the actual radial geometry and plane field.
The true joint radius chain rule gives FULL boundary trajectories.
Bounded interior jets and closed continuity yield genuine AC before
prescribed-field Osgood uniqueness identifies them with the ORIGINAL
constructed point flow. Scalar angular surjectivity supplies the entire
contour-range image, with no boundary-image assumption.

The displayed field and radial-normal hypotheses are honest analytical
inputs. Their source-only contour/auxiliary-canonical-field application
and literal density transport are separate, not assumed as structure data.
-/
import EulerLean.Patch.RadialAngularVelocity

noncomputable section
namespace EulerLean.Patch.RadialOsgoodBoundaryTransport
open Set Filter MeasureTheory Euler
open scoped Topology ContDiff

theorem lipschitz_of_interior_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T U:ℝ} (hT:0<T) (hU:0≤U) {f v:ℝ→E}
    (hc:ContinuousOn f (Icc 0 T)) (hd:∀t∈Ioo (0:ℝ) T,HasDerivAt f (v t) t)
    (hv:∀t∈Ioo (0:ℝ) T,‖v t‖≤U) : LipschitzOnWith ⟨U,hU⟩ f (Icc 0 T) := by
  have hLip : LipschitzOnWith ⟨U,hU⟩ f (Ioo 0 T) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Ioo 0 T)
      (fun t ht=>(hd t ht).hasDerivWithinAt) (fun t ht=>by exact_mod_cast hv t ht)
  have hc' : ContinuousOn f (closure (Ioo 0 T)) := by rwa [closure_Ioo hT.ne]
  have hh := hLip.closure hc'
  rwa [closure_Ioo hT.ne] at hh

theorem boundary_image {T U A C:ℝ} {W:ℝ→Plane→Plane} {R:ℝ×ℝ→ℝ}
    (hT:0<T) (hU:0≤U) (hA:0<A) (hC:0≤C) (hRange:1+4*U*T≤A)
    (hW:ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ))
    (hSpeed:∀t∈Icc (0:ℝ) T,∀x,‖W t x‖≤U)
    (hMod:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤3*A→
      ‖W t x-W t y‖≤C*Osgood.osgoodModulus (3*A) ‖x-y‖)
    (hR:ContinuousOn R (Icc 0 T ×ˢ univ))
    (hRC1:ContDiffOn ℝ 1 R (Ioo 0 T ×ˢ univ))
    (hBounds:∀t∈Icc (0:ℝ) T,∀θ,(1:ℝ)/2≤R (t,θ) ∧ R (t,θ)≤2)
    (hLip:∀t∈Icc (0:ℝ) T,∀a b,|R (t,a)-R (t,b)|≤|a-b|)
    (hNormal:∀t∈Ioo (0:ℝ) T,∀θ,
      fderiv ℝ R (t,θ) (1,0)=inner ℝ
        (RadialNormalProjection.normal (R (t,θ)) (fderiv ℝ R (t,θ) (0,1)) (kernelCircle 1 θ))
        (W t (R (t,θ) • kernelCircle 1 θ))) :
    ∀t∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T W t '' Set.range (RadialDomain.contour (fun θ=>R (0,θ)))=
        Set.range (RadialDomain.contour (fun θ=>R (t,θ))) := by
  let q : ℝ→ℝ→ℝ := fun t=>RadialAngularVelocity.velocity (fun θ=>R (t,θ)) (W t)
  have hq : ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ univ) :=
    RadialAngularVelocity.continuousOn_velocity (R:=fun t θ=>R (t,θ)) (W:=W) hR hW
      (fun t ht θ=>ne_of_gt (lt_of_lt_of_le (by norm_num) (hBounds t ht θ).1))
  have hqSpeed : ∀t∈Icc (0:ℝ) T,∀a,|q t a|≤2*U :=
    fun t ht a=>RadialAngularVelocity.speed (fun θ=>(hBounds t ht θ).1) (hSpeed t ht) a
  have hqMod : ∀t∈Icc (0:ℝ) T,∀a b,|a-b|≤A→
      |q t a-q t b|≤(6*(U+C))*Osgood.osgoodModulus A |a-b| :=
    fun t ht a b hab=>RadialAngularVelocity.modulus hA hC (fun θ=>(hBounds t ht θ).1)
      (fun θ=>(hBounds t ht θ).2) (hLip t ht) (hSpeed t ht) (hMod t ht) a b hab
  have hqU : 0≤2*U := by positivity
  have hqC : 0≤6*(U+C) := by positivity
  have hqRange : 1+2*(2*U)*T≤A := by nlinarith
  have hWA : 0<3*A := by positivity
  have hWRange : 1+2*U*T≤3*A := by nlinarith [mul_nonneg hU hT.le]
  have hAngleC1 (a:ℝ) : ContDiff ℝ 1 (fun t=>AngularOsgoodCharacteristics.forward T q t a) := by
    exact Complex.reCLM.contDiff.comp
      (IntervalContinuousFlow.contDiff_forward hT hqU hA hqC hqRange
        (AngularOsgoodCharacteristics.continuous_lift hq) (AngularOsgoodCharacteristics.speed_lift hqSpeed)
        (AngularOsgoodCharacteristics.modulus_lift hA hqC hqMod) (a:ℂ))
  have hCurve (a:ℝ) :
      let θ := fun t=>AngularOsgoodCharacteristics.forward T q t a
      let f := fun t=>R (t,θ t) • kernelCircle 1 (θ t)
      ContinuousOn f (Icc 0 T) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt f (W t (f t)) t) ∧
      f 0=R (0,a) • kernelCircle 1 a := by
    let θ := fun t=>AngularOsgoodCharacteristics.forward T q t a
    let f := fun t=>R (t,θ t) • kernelCircle 1 (θ t)
    have hθ : Continuous θ := (hAngleC1 a).continuous
    have hc : ContinuousOn f (Icc 0 T) :=
      (hR.comp (continuous_id.prodMk hθ).continuousOn (fun t ht=>⟨ht,mem_univ _⟩)).smul
        ((continuous_kernelCircle 1).comp hθ).continuousOn
    refine ⟨hc,?_,?_⟩
    · intro t ht
      have hD : HasFDerivAt R (fderiv ℝ R (t,θ t)) (t,θ t) :=
        ((hRC1.differentiableOn (by norm_num)) (t,θ t) ⟨ht,mem_univ _⟩).differentiableAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩) |>.hasFDerivAt
      exact RadialBoundaryCharacteristics.hasDerivAt_boundary hD
        (ne_of_gt (lt_of_lt_of_le (by norm_num) (hBounds t (Ioo_subset_Icc_self ht) _).1))
        (W t (f t)) (hNormal t ht (θ t))
        (AngularOsgoodCharacteristics.hasDerivAt_forward hT hqU hA hqC hqRange
          hq hqSpeed hqMod (Ioo_subset_Icc_self ht) a)
    · dsimp only [f,θ]
      rw [AngularOsgoodCharacteristics.forward_zero hT hqU hA hqC hqRange hq hqSpeed hqMod a]
  have hEqual (a:ℝ) : ∀t∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T W t (R (0,a) • kernelCircle 1 a)=
        R (t,AngularOsgoodCharacteristics.forward T q t a) •
          kernelCircle 1 (AngularOsgoodCharacteristics.forward T q t a) := by
    let θ := fun t=>AngularOsgoodCharacteristics.forward T q t a
    let f := fun t=>R (t,θ t) • kernelCircle 1 (θ t)
    have hf := hCurve a
    have hAC : AbsolutelyContinuousOnInterval f 0 T := by
      have hh := lipschitz_of_interior_jets hT hU hf.1 hf.2.1
        (fun t ht=>hSpeed t (Ioo_subset_Icc_self ht) _)
      have hh' : LipschitzOnWith ⟨U,hU⟩ f (uIcc 0 T) := by
        simpa only [uIcc_of_le hT.le] using hh
      exact hh'.absolutelyContinuousOnInterval
    have hx := IntervalContinuousFlow.contDiff_forward hT hU hWA hC hWRange hW hSpeed hMod
      (R (0,a) • kernelCircle 1 a)
    apply IntervalContinuousFlow.ac_trajectories_unique hT.le hU hWA hC (by linarith) hSpeed hMod
      hx.contDiffOn.absolutelyContinuousOnInterval hAC
      ((IntervalContinuousFlow.forward_zero hT hU hWA hC hWRange hW hSpeed hMod _).trans hf.2.2.symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact IntervalContinuousFlow.hasDerivAt_forward hT hU hWA hC hWRange hW hSpeed hMod
        (Ioo_subset_Icc_self ht) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hf.2.1 t ht
  intro t ht
  ext y
  constructor
  · rintro ⟨x,⟨a,rfl⟩,rfl⟩
    exact ⟨AngularOsgoodCharacteristics.forward T q t a,hEqual a t ht |>.symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := (AngularOsgoodCharacteristics.bijective_forward
      hT hqU hA hqC hqRange hq hqSpeed hqMod ht).2 a
    refine ⟨R (0,b) • kernelCircle 1 b,⟨b,rfl⟩,?_⟩
    simpa only [RadialDomain.contour,hb] using hEqual b t ht

end EulerLean.Patch.RadialOsgoodBoundaryTransport
