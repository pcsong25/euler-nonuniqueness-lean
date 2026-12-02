import EulerLean.Vortex.SourceShapeProjection
import EulerLean.Vortex.ReceiverStrain
import EulerLean.Vortex.RotationNormalization
/-! Exact finite reference U-row, manuscript19 and53–58.
Every real phase is allowed. The reference shape is ACTUAL ((1,0,0),(theta,0));
its positive axis has angle theta+pi/4 and its negative axis points downward
in that frame. The true shape differential is identified with the previously
proved receiver strain projection. No Euler-field approximation, model-force
hypothesis, family selection, phase adjustment, weighted sign or Main follows.
Four auxiliary declarations remain private.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceShapeReferenceProjection
open Set FullChartSmooth Reconstruction SignedMoment KernelGradient
private theorem reference_reconstruction (theta:ℝ) :
    fromSaddle 1 0 0 theta=(positive 1 1 (Real.pi/2) theta,negative 1 1 (Real.pi/2) theta) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  norm_num [fromSaddle,inverseRadius,inverseRadiusRatio,inverseAngle,h4]
private theorem reference_axes :
    fromSaddle 1 0 0 (-Real.pi/4) =
      ((positiveRadius 1 1:Plane), (negativeRadius 1 1:Plane)*(-Complex.I)) := by
  rw [reference_reconstruction]
  apply Prod.ext
  · simp [positive,show -Real.pi/4+(Real.pi/2)/2=0 by ring,phase]
  · simp only [negative,show -Real.pi/4-(Real.pi/2)/2=-(Real.pi/2) by ring]
    congr 1
    apply Complex.ext <;> simp
private theorem axes_affine (T:Plane→L[ℝ]Plane) (a:AxesOffset) :
    CenteredChart.axesCLM (fun i=>T (pointsCLM a i))=((T a.1.1,T a.1.2),T a.2) := by
  rw [show (fun i=>T (pointsCLM a i))=pointsCLM ((T a.1.1,T a.1.2),T a.2) from ?_]
  exact CenteredChart.axes_points _
  have hhalf (x:Plane) : x/2=(1/2:ℝ) • x := by
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have hdiv (x:Plane) : T (x/2)=T x/2 := by rw [hhalf,map_smul,←hhalf]
  funext i
  fin_cases i <;>
    simp [pointsCLM,pointsLinear,CenteredGeometry.points,map_add,map_sub,map_neg,hdiv]
private theorem rotated_reference (c z w:Plane) (q:Circle)
    (hzim:z.im=0) (hwre:w.re=0)
    (hA:Intrinsic.A z w=1) (hR:Intrinsic.R z w=1) (hC:Intrinsic.C z w=1) :
    fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2) (rotation q z,rotation q w)
      (antiLinear c (rotation q z),antiLinear c (rotation q w))=
      ReceiverCoefficient.projection (isometryConjugate (rotation q).symm (antiLinear c)) := by
  have hz : z≠0 := by intro h;simp [h,Intrinsic.R] at hR
  have hw : w≠0 := by intro h;simp [h,Intrinsic.R] at hR
  let rb : VortexState→L[ℝ]VortexState :=
    ((rotation q).symm:Plane→L[ℝ]Plane).prodMap ((rotation q).symm:Plane→L[ℝ]Plane)
  have hAt : rb (rotation q z,rotation q w)=(z,w) := by
    change ((rotation q).symm (rotation q z),(rotation q).symm (rotation q w))=(z,w)
    rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have hb : HasFDerivAt (fun p:VortexState=>ActualSaddle.U p.1 p.2)
      (fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2) (z,w))
      (rb (rotation q z,rotation q w)) := by
    rw [hAt]
    exact (ReceiverStrain.differentiableAt_actualU hz hw (by rw [hA];norm_num)).hasFDerivAt
  have hh:=hb.comp (rotation q z,rotation q w) rb.hasFDerivAt
  have hd : HasFDerivAt (fun p:VortexState=>ActualSaddle.U p.1 p.2)
      ((fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2) (z,w)).comp rb)
      (rotation q z,rotation q w) := by
    change HasFDerivAt
      (fun p:VortexState=>ActualSaddle.U ((rotation q).symm p.1) ((rotation q).symm p.2)) _ _ at hh
    simpa only [rotation_symm,RotationNormalization.U_rotation] using hh
  rw [hd.fderiv]
  change fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2) (z,w)
    (isometryConjugate (rotation q).symm (antiLinear c) z,
      isometryConjugate (rotation q).symm (antiLinear c) w)=_
  rw [rotation_symm,ReceiverCoefficient.isometryConjugate_rotation_antiLinear,
    ReceiverCoefficient.projection_antiLinear]
  exact ReceiverStrain.fderiv_actualU_antiLinear_reference _ z w hzim hwre hA hR hC
theorem reference_affine_u (theta:ℝ) (T:Plane→L[ℝ]Plane)
    (hsym:(T Complex.I).re=(T 1).im)
    (htrace:(T 1).re+(T Complex.I).im=0) :
    (SourceShapeProjection.projected ((1,0,0),(theta,0)) (fun x=>T x)).2.1=
      ReceiverCoefficient.projection
        (isometryConjugate (rotation (Circle.exp (-(theta+Real.pi/4)))) T) := by
  let b:=fromSaddle 1 0 0 (-Real.pi/4)
  let q:=Circle.exp (theta+Real.pi/4)
  have hzim : b.1.im=0 := by simp [b,reference_axes]
  have hwre : b.2.re=0 := by simp [b,reference_axes]
  have hA : Intrinsic.A b.1 b.2=1 := by
    dsimp only [b]
    rw [reference_reconstruction]
    exact intrinsic_A 1 1 _ _ (by norm_num) (by norm_num)
  have hR : Intrinsic.R b.1 b.2=1 := by
    dsimp only [b]
    rw [reference_reconstruction]
    exact intrinsic_R 1 1 _ _ (by norm_num) (by norm_num)
  have hC : Intrinsic.C b.1 b.2=1 := by
    dsimp only [b]
    rw [reference_reconstruction]
    simpa using intrinsic_C 1 1 (Real.pi/2) (-Real.pi/4) (by norm_num) (by norm_num)
  have hPhase : (q:Plane)=phase (theta+Real.pi/4) := by
    simp only [q,Circle.coe_exp,phase,mul_comm]
  have hRec : fromSaddle 1 0 0 theta=(rotation q b.1,rotation q b.2) := by
    have hh:=fromSaddle_orientation_shift 1 0 0 (-Real.pi/4) (theta+Real.pi/4)
    simpa only [show -Real.pi/4+(theta+Real.pi/4)=theta by ring,rotation_apply,hPhase] using hh
  have hAxes : inverseTuple ((1,0,0),(theta,0))=((rotation q b.1,rotation q b.2),0) := by
    change (fromSaddle 1 0 0 theta,0)=_
    rw [hRec]
  let a:AxesOffset:=((rotation q b.1,rotation q b.2),0)
  obtain ⟨Cf,hCf,hBound⟩:=SourceShapeProjection.exists_shape_derivative_bound
  have hSmooth : ContDiffAt ℝ (⊤:ℕ∞) SourceShapeProjection.shapeMap a := by
    have hh:=(hBound ((1,0,0),(theta,0)) (by norm_num [smallSaddleBox]) (by norm_num)).1
    rwa [hAxes] at hh
  have hz : b.1≠0 := by intro h;simp [h,Intrinsic.R] at hR
  have hw : b.2≠0 := by intro h;simp [h,Intrinsic.R] at hR
  have hDiff := ReceiverStrain.differentiableAt_actualU
    ((rotation q).map_ne_zero_iff.mpr hz) ((rotation q).map_ne_zero_iff.mpr hw)
    (by
      change 0<Intrinsic.A (rotation q b.1) (rotation q b.2)
      rw [RotationNormalization.A_rotation,hA]
      norm_num)
  have hActual:=hDiff.hasFDerivAt.comp a (ContinuousLinearMap.fst ℝ VortexState Plane).hasFDerivAt
  have hRow := (hSmooth.differentiableAt (by norm_num)).hasFDerivAt.snd.fst
  have heq:=hRow.unique hActual
  have hValue:=congrArg (fun L=>L ((T (rotation q b.1),T (rotation q b.2)),0)) heq
  have hT:=ReceiverStrain.eq_antiLinear_of_symmetric_traceFree T hsym htrace
  change ((fderiv ℝ SourceShapeProjection.shapeMap (inverseTuple ((1,0,0),(theta,0))))
    (CenteredChart.axesCLM (fun i=>T (pointsCLM (inverseTuple ((1,0,0),(theta,0))) i)))).2.1=_
  rw [axes_affine,hAxes]
  calc
    _=fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2)
      (rotation q b.1,rotation q b.2) (T (rotation q b.1),T (rotation q b.2)) := by
        change ((fderiv ℝ SourceShapeProjection.shapeMap a)
          ((T (rotation q b.1),T (rotation q b.2)),0)).2.1=
          fderiv ℝ (fun p:VortexState=>ActualSaddle.U p.1 p.2)
            (rotation q b.1,rotation q b.2) (T (rotation q b.1),T (rotation q b.2)) at hValue
        simpa only [map_zero] using hValue
    _=ReceiverCoefficient.projection (isometryConjugate (rotation q).symm T) := by
      rw [hT]
      exact rotated_reference (T 1) b.1 b.2 q hzim hwre hA hR hC
    _= _ := by rw [rotation_symm];simp only [q,Circle.exp_neg]
end EulerLean.Vortex.SourceShapeReferenceProjection
