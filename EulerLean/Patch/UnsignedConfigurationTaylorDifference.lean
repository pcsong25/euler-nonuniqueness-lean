import EulerLean.Patch.NeutralClusterVelocityTaylor
import EulerLean.Vortex.SourceArcFieldLipschitz

/-!
# Unsigned four-centroid Taylor corrections in two actual fields

Source printed51: centering at the ACTUAL unsigned arithmetic mean
cancels the affine term exactly. True ambient second derivatives on the
whole closed receiving balls then preserve d^2 times the shape change
and the QUIET squared-position factor in the field change. No signed
impulse, assigned remainder law, graph, transport jet or phase is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UnsignedConfigurationTaylorDifference
open Set Filter MeasureTheory Vortex ConfigurationField
open scoped Topology

/-- The actual unsigned mean cancels EVERY fixed linear map. -/
theorem affine_cancellation (F:Plane→Plane) (b:Configuration):
    let c:=SourceRigidResidual.mean b
    SourceRigidResidual.mean (fun i=>F (b i))-F c=
      SourceRigidResidual.mean (fun i=>F (b i)-F c-fderiv ℝ F c (b i-c)):=by
  dsimp only
  let c:=SourceRigidResidual.mean b
  have hzero:(b 0-c)+(b 1-c)+(b 2-c)+(b 3-c)=0:=by
    dsimp only [c,SourceRigidResidual.mean,Vortex.centroid]
    ring
  have hlinear:fderiv ℝ F c (b 0-c)+fderiv ℝ F c (b 1-c)+
      fderiv ℝ F c (b 2-c)+fderiv ℝ F c (b 3-c)=0:=by
    rw [←map_add,←map_add,←map_add,hzero,map_zero]
  have hsum:(F (b 0)-F c-fderiv ℝ F c (b 0-c))+
      (F (b 1)-F c-fderiv ℝ F c (b 1-c))+
      (F (b 2)-F c-fderiv ℝ F c (b 2-c))+
      (F (b 3)-F c-fderiv ℝ F c (b 3-c))=
      (F (b 0)+F (b 1)+F (b 2)+F (b 3))-4*F c-
        (fderiv ℝ F c (b 0-c)+fderiv ℝ F c (b 1-c)+
          fderiv ℝ F c (b 2-c)+fderiv ℝ F c (b 3-c)):=by ring
  change _= ((F (b 0)-F c-fderiv ℝ F c (b 0-c))+
      (F (b 1)-F c-fderiv ℝ F c (b 1-c))+
      (F (b 2)-F c-fderiv ℝ F c (b 2-c))+
      (F (b 3)-F c-fderiv ℝ F c (b 3-c)))/4
  rw [hsum,hlinear,sub_zero]
  change (F (b 0)+F (b 1)+F (b 2)+F (b 3))/4-F c=_
  ring

private theorem translated_second {F0 F1:Plane→Plane} (c0 c1 z:Plane)
    (h0:ContDiffAt ℝ 2 F0 (c0+z)) (h1:ContDiffAt ℝ 2 F1 (c1+z)):
    fderiv ℝ (fderiv ℝ (fun x=>F1 (c1+x)-F0 (c0+x))) z=
      fderiv ℝ (fderiv ℝ F1) (c1+z)-fderiv ℝ (fderiv ℝ F0) (c0+z):=by
  have hd0:ContDiffAt ℝ 2 (fun x=>F0 (c0+x)) z:=h0.comp z (contDiffAt_const.add contDiffAt_id)
  have hd1:ContDiffAt ℝ 2 (fun x=>F1 (c1+x)) z:=h1.comp z (contDiffAt_const.add contDiffAt_id)
  have hgrad: fderiv ℝ (fun x=>F1 (c1+x)-F0 (c0+x))=ᶠ[𝓝 z]
      (fun x=>fderiv ℝ F1 (c1+x)-fderiv ℝ F0 (c0+x)):=by
    filter_upwards [hd0.eventually (by norm_num),hd1.eventually (by norm_num)] with x hx0 hx1
    rw [fderiv_fun_sub (hx1.differentiableAt (by norm_num)) (hx0.differentiableAt (by norm_num)),
      fderiv_comp_add_left,fderiv_comp_add_left]
  have hD0:=((h0.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD1:=((h1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD:=((hD1.comp z ((hasFDerivAt_id z).const_add c1)).sub
    (hD0.comp z ((hasFDerivAt_id z).const_add c0)))
  have hj:HasFDerivAt (fun x=>fderiv ℝ F1 (c1+x)-fderiv ℝ F0 (c0+x))
      (fderiv ℝ (fderiv ℝ F1) (c1+z)-fderiv ℝ (fderiv ℝ F0) (c0+z)) z:=by
    simpa only [ContinuousLinearMap.comp_id,Pi.sub_apply,Function.comp_def] using! hD
  exact (hj.congr_of_eventuallyEq hgrad).fderiv

/-- Exact unsigned cancellation and a proportional quadratic two-history bound.
The whole closed balls, including radius zero, carry genuine ambient C2 jets. -/
theorem difference {d Q H Hdelta:ℝ} (hd:0<d) (hQ:0≤Q) (hH:0≤H) (_hDelta:0≤Hdelta)
    (b:Fin 2→Configuration) (F:Fin 2→Plane→Plane):
    let c:=fun h=>SourceRigidResidual.mean (b h)
    let Y:=fun h i=>d⁻¹ • (b h i-c h)
    (∀h i,‖Y h i‖≤Q)→
    (∀h x,x∈Metric.closedBall (c h) (d*Q)→ContDiffAt ℝ 2 (F h) x)→
    (∀x∈Metric.closedBall (c 1) (d*Q),‖fderiv ℝ (fderiv ℝ (F 1)) x‖≤H)→
    (∀z∈Metric.closedBall (0:Plane) (d*Q),
      ‖fderiv ℝ (fderiv ℝ (F 1)) (c 1+z)-fderiv ℝ (fderiv ℝ (F 0)) (c 0+z)‖≤Hdelta)→
    let E:=fun h=>SourceRigidResidual.mean (fun i=>F h (b h i))-F h (c h)
    (∀h,E h=SourceRigidResidual.mean (fun i=>F h (b h i)-F h (c h)-
      fderiv ℝ (F h) (c h) (b h i-c h))) ∧
    ‖E 1-E 0‖≤H*d^2*Q*‖(Y 1:Configuration)-Y 0‖+
      Hdelta*d^2*(∑i:Fin 4,‖Y 0 i‖^2)/4:=by
  dsimp only
  let c:=fun h=>SourceRigidResidual.mean (b h)
  let Y:Fin 2→Configuration:=fun h i=>d⁻¹ • (b h i-c h)
  let E:=fun h=>SourceRigidResidual.mean (fun i=>F h (b h i))-F h (c h)
  intro hY hF hHess hDiff
  let rho:=d*Q
  let S:=Metric.closedBall (0:Plane) rho
  let R:=fun h x=>F h (c h+x)-F h (c h)-fderiv ℝ (F h) (c h) x
  let G:=fun x=>F 1 (c 1+x)-F 0 (c 0+x)
  have hrho:0≤rho:=mul_nonneg hd.le hQ
  have h0:(0:Plane)∈S:=Metric.mem_closedBall.mpr (by simpa using hrho)
  have hshift (h:Fin 2) (x:Plane) (hx:x∈S):c h+x∈Metric.closedBall (c h) rho:=by
    simpa only [S,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hx
  have hScale (h:Fin 2) (i:Fin 4):d • Y h i=b h i-c h:=by
    dsimp only [Y]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hmem (h:Fin 2) (i:Fin 4):d • Y h i∈S:=by
    change d • Y h i∈Metric.closedBall (0:Plane) (d*Q)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hY h i) hd.le
  have hRjet (x:Plane) (hx:x∈S):HasFDerivAt (R 1)
      (fderiv ℝ (F 1) (c 1+x)-fderiv ℝ (F 1) (c 1)) x:=by
    have ht:=((hF 1 _ (hshift 1 x hx)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_add (c 1))
    simpa only [R,ContinuousLinearMap.comp_id,Pi.sub_apply,Function.comp_def] using!
      (ht.sub_const (F 1 (c 1))).sub (fderiv ℝ (F 1) (c 1)).hasFDerivAt
  have hDR (x:Plane) (hx:x∈S):
      ‖fderiv ℝ (F 1) (c 1+x)-fderiv ℝ (F 1) (c 1)‖≤H*rho:=by
    have hc: c 1∈Metric.closedBall (c 1) rho:=Metric.mem_closedBall.mpr (by simpa using hrho)
    have hh:=(convex_closedBall (c 1) rho).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>((hF 1 w hw).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
      hHess hc (hshift 1 x hx)
    simp only [add_sub_cancel_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hx) hH)
  have hShape (i:Fin 4):‖R 1 (d • Y 1 i)-R 1 (d • Y 0 i)‖≤H*d^2*Q*‖Y 1-Y 0‖:=by
    have hh:=(convex_closedBall (0:Plane) rho).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hRjet x hx).differentiableAt)
      (fun x hx=>by rw [(hRjet x hx).fderiv];exact hDR x hx) (hmem 0 i) (hmem 1 i)
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg hd.le] at hh
    have hi:‖Y 1 i-Y 0 i‖≤‖Y 1-Y 0‖:=norm_le_pi_norm (Y 1-Y 0) i
    exact (hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hd.le)
      (mul_nonneg hH hrho))).trans_eq (by dsimp only [rho];ring)
  have hGC2 (x:Plane) (hx:x∈S):ContDiffAt ℝ 2 G x:=
    ((hF 1 _ (hshift 1 x hx)).comp x (contDiffAt_const.add contDiffAt_id)).sub
      ((hF 0 _ (hshift 0 x hx)).comp x (contDiffAt_const.add contDiffAt_id))
  have hG2 (x:Plane) (hx:x∈S):‖fderiv ℝ (fderiv ℝ G) x‖≤Hdelta:=by
    rw [show fderiv ℝ (fderiv ℝ G) x=
        fderiv ℝ (fderiv ℝ (F 1)) (c 1+x)-fderiv ℝ (fderiv ℝ (F 0)) (c 0+x) from
      translated_second (c 0) (c 1) x (hF 0 _ (hshift 0 x hx)) (hF 1 _ (hshift 1 x hx))]
    exact hDiff x hx
  have hGfirst:fderiv ℝ G 0=fderiv ℝ (F 1) (c 1)-fderiv ℝ (F 0) (c 0):=by
    have h0F:=(hF 0 _ (hshift 0 0 h0)).differentiableAt (by norm_num)
    have h1F:=(hF 1 _ (hshift 1 0 h0)).differentiableAt (by norm_num)
    dsimp only [G]
    rw [fderiv_fun_sub (by simpa only [add_zero] using
        (differentiableAt_comp_add_left (c 1)).mpr h1F)
      (by simpa only [add_zero] using (differentiableAt_comp_add_left (c 0)).mpr h0F),
      fderiv_comp_add_left,fderiv_comp_add_left,add_zero,add_zero]
  have hField (i:Fin 4):‖R 1 (d • Y 0 i)-R 0 (d • Y 0 i)‖≤
      Hdelta*d^2*‖Y 0 i‖^2:=by
    have hh:=NeutralClusterVelocityTaylor.convex_remainder_bound (convex_closedBall (0:Plane) rho)
      hGC2 hG2 h0 (hmem 0 i)
    rw [hGfirst] at hh
    have he:G (d • Y 0 i)-G 0-(fderiv ℝ (F 1) (c 1)-fderiv ℝ (F 0) (c 0)) (d • Y 0 i)=
        R 1 (d • Y 0 i)-R 0 (d • Y 0 i):=by
      simp only [G,R,add_zero,sub_apply]
      calc
        _=((F 1 (c 1+d • Y 0 i)-F 1 (c 1))-
            (F 0 (c 0+d • Y 0 i)-F 0 (c 0)))-
            (fderiv ℝ (F 1) (c 1) (d • Y 0 i)-fderiv ℝ (F 0) (c 0) (d • Y 0 i)):=
          congrArg (fun z=>z-(fderiv ℝ (F 1) (c 1) (d • Y 0 i)-
            fderiv ℝ (F 0) (c 0) (d • Y 0 i))) (sub_sub_sub_comm _ _ _ _)
        _= _:=sub_sub_sub_comm _ _ _ _
    simp only [sub_zero] at hh
    rw [he,norm_smul,Real.norm_of_nonneg hd.le,mul_pow] at hh
    exact hh.trans_eq (by ring)
  have hCancel (h:Fin 2):E h=SourceRigidResidual.mean (fun i=>R h (d • Y h i)):=by
    rw [show E h=SourceRigidResidual.mean (fun i=>F h (b h i)-F h (c h)-
      fderiv ℝ (F h) (c h) (b h i-c h)) from affine_cancellation (F h) (b h)]
    congr 1
    funext i
    dsimp only [R]
    rw [hScale,add_sub_cancel]
  refine ⟨fun h=>affine_cancellation (F h) (b h),?_⟩
  change ‖E 1-E 0‖≤H*d^2*Q*‖Y 1-Y 0‖+Hdelta*d^2*(∑i:Fin 4,‖Y 0 i‖^2)/4
  rw [hCancel 1,hCancel 0]
  have hMeanShape:‖SourceRigidResidual.mean (fun i=>R 1 (d • Y 1 i))-
      SourceRigidResidual.mean (fun i=>R 1 (d • Y 0 i))‖≤H*d^2*Q*‖Y 1-Y 0‖:=by
    apply (SourceArcFieldLipschitz.mean_difference_bound _ _).trans
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hShape
  have hMeanField:‖SourceRigidResidual.mean (fun i=>R 1 (d • Y 0 i))-
      SourceRigidResidual.mean (fun i=>R 0 (d • Y 0 i))‖≤
      Hdelta*d^2*(∑i:Fin 4,‖Y 0 i‖^2)/4:=by
    have he:SourceRigidResidual.mean (fun i=>R 1 (d • Y 0 i))-
        SourceRigidResidual.mean (fun i=>R 0 (d • Y 0 i))=
        (∑i:Fin 4,(R 1 (d • Y 0 i)-R 0 (d • Y 0 i)))/4:=by
      simp only [SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four]
      ring
    rw [he,norm_div]
    norm_num only [Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun i _=>hField i)).trans_eq (Finset.mul_sum _ _ _).symm)) (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hMeanShape hMeanField)

end EulerLean.Patch.UnsignedConfigurationTaylorDifference
