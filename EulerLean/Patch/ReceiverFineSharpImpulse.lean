import EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
import EulerLean.Patch.ReceiverImpulseWeightedIntegral

/-! Sharp source5.10 fine impulse columns from actual receiving-scale Hessians. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverFineSharpImpulse
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling Scales
open WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerCenteredFieldC1 SourceOffsetProjection SelectedFineLowerOffsetAffineHelper
open scoped ENNReal Topology

-- Standard mathlib operator-norm structures, matching the source proof.
local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

/-! Literal private proof ports for actual normalized lower fields/Taylor.
Existing public data predicates and their standard operator norms are reused; no parent is changed. -/
private theorem second_sum {ι:Type*}[Fintype ι](f:ι→Plane→Plane)(x:Plane)
    (hf:∀i,ContDiffAt ℝ 2 (f i) x):
    fderiv ℝ (fderiv ℝ (fun y=>∑i,f i y)) x=∑i,fderiv ℝ (fderiv ℝ (f i)) x:=by
  have hNear:∀ᶠy in 𝓝 x,∀i,ContDiffAt ℝ 2 (f i) y:=
    eventually_all.mpr (fun i=>(hf i).eventually (by norm_num))
  have hGrad:fderiv ℝ (fun y=>∑i,f i y)=ᶠ[𝓝 x] (fun y=>∑i,fderiv ℝ (f i) y):=by
    filter_upwards [hNear] with y hy
    exact fderiv_fun_sum (fun i _=>(hy i).differentiableAt (by norm_num))
  have hD:HasFDerivAt (fun y=>∑i,fderiv ℝ (f i) y)
      (∑i,fderiv ℝ (fderiv ℝ (f i)) x) x:=by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (((hf i).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact (hD.congr_of_eventuallyEq hGrad).fderiv

private theorem second_sub {f0 f1:Plane→Plane}{x:Plane}
    (h0:ContDiffAt ℝ 2 f0 x)(h1:ContDiffAt ℝ 2 f1 x):
    fderiv ℝ (fderiv ℝ (f1-f0)) x=fderiv ℝ (fderiv ℝ f1) x-fderiv ℝ (fderiv ℝ f0) x:=by
  have hg:fderiv ℝ (f1-f0)=ᶠ[𝓝 x] (fun y=>fderiv ℝ f1 y-fderiv ℝ f0 y):=by
    filter_upwards [h0.eventually (by norm_num),h1.eventually (by norm_num)] with y hy0 hy1
    exact fderiv_fun_sub (hy1.differentiableAt (by norm_num)) (hy0.differentiableAt (by norm_num))
  have hD:=(((h1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).sub
    (((h0.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
  exact (hD.congr_of_eventuallyEq hg).fderiv

private theorem normalized_jets {d τ:ℝ}(hd:d≠0)(U:Plane→Plane)(c z:Plane)
    (hU:ContDiffAt ℝ 2 U (c+d • z)):
    let F:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
    ContDiffAt ℝ 2 F z ∧
    HasFDerivAt F (τ • fderiv ℝ U (c+d • z)) z ∧
    HasFDerivAt (fderiv ℝ F)
      (τ • ((fderiv ℝ (fderiv ℝ U) (c+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane))) z:=by
  dsimp only
  let F:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
  have hAff (w:Plane):HasFDerivAt (fun z:Plane=>c+d • z) (d • ContinuousLinearMap.id ℝ Plane) w:=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
  have hFirst (w:Plane)(hw:DifferentiableAt ℝ U (c+d • w)):
      HasFDerivAt F (τ • fderiv ℝ U (c+d • w)) w:=by
    have hh:=(((hw.hasFDerivAt.comp w (hAff w)).sub_const (U c)).const_smul (τ/d))
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,div_mul_cancel₀ _ hd]
  have hNear:∀ᶠw in 𝓝 (c+d • z),ContDiffAt ℝ 2 U w:=hU.eventually (by norm_num)
  have hGrad:fderiv ℝ F=ᶠ[𝓝 z] (fun w=>τ • fderiv ℝ U (c+d • w)):=by
    filter_upwards [(hAff z).continuousAt.tendsto.eventually hNear] with w hw
    exact (hFirst w (hw.differentiableAt (by norm_num))).fderiv
  have hDU:=((hU.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hSecond:=(hDU.comp z (hAff z)).const_smul τ
  have hAffC2:ContDiffAt ℝ 2 (fun w:Plane=>c+d • w) z:=
    contDiffAt_const.add (contDiffAt_id.const_smul d)
  have hConst:ContDiffAt ℝ 2 (fun _:Plane=>U c) z:=contDiffAt_const
  have hFC2:ContDiffAt ℝ 2 F z:=((hU.comp z hAffC2).sub hConst).const_smul (τ/d)
  exact ⟨hFC2,hFirst z (hU.differentiableAt (by norm_num)),hSecond.congr_of_eventuallyEq hGrad⟩

private theorem scaled_second_norm {τ d H:ℝ}(hτ:0≤τ)(hd:0≤d)
    (A:Plane→L[ℝ](Plane→L[ℝ]Plane))(hA:‖A‖≤H):
    ‖τ • (A.comp (d • ContinuousLinearMap.id ℝ Plane))‖≤τ*d*H:=by
  rw [norm_smul,Real.norm_of_nonneg hτ]
  have hh:=mul_le_mul_of_nonneg_left (A.opNorm_comp_le (d • ContinuousLinearMap.id ℝ Plane)) hτ
  rw [norm_smul,Real.norm_of_nonneg hd,ContinuousLinearMap.norm_id,mul_one] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hd) hτ)).trans_eq (by ring)

private theorem normalized_lower_second_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t:=by
  classical
  refine ⟨hMean,hCentered,hActual,?_⟩
  dsimp only [NormalizedLowerSecondData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have h0:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hCenteredAt:=hCentered t ht hClock
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i:=hCenteredAt.1 h i
  let V:=fun h (j:Fin n) l=>canonicalVelocity (fun w=>(Scales.Gamma q L j*strength l)*μ h j l t w)
  have hTag (h:Fin 2)(j:Fin n)(l:Fin 4)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      ContDiffAt ℝ 2 (V h j l) x ∧
      ‖fderiv ℝ (fderiv ℝ (V h j l)) x‖≤2*Scales.Gamma q L j/(ell j)^3:=
    (hMean j n le_rfl (Ne.symm (Nat.ne_of_lt j.isLt)) t ht (hClock j)).1 l h x hx
  have hUEq (h:Fin 2):U h=(fun x=>∑j:Fin n,∑l:Fin 4,V h j l x):=by
    funext x
    simp only [U,HierarchyNormalizedRemoteSplit.lower,HierarchyVelocitySplitting.configuration]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L j*strength l) (μ h j l t)) x).symm
  have hUC2 (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):ContDiffAt ℝ 2 (U h) x:=by
    rw [hUEq h]
    exact ContDiffAt.sum (fun j (_:j∈Finset.univ)=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>(hTag h j l x hx).1))
  have hUSec (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      fderiv ℝ (fderiv ℝ (U h)) x=∑j:Fin n,∑l:Fin 4,fderiv ℝ (fderiv ℝ (V h j l)) x:=by
    rw [hUEq h,second_sum (fun (j:Fin n) y=>∑l:Fin 4,V h j l y) x
      (fun j=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>(hTag h j l x hx).1))]
    exact Finset.sum_congr rfl (fun j _=>second_sum (V h j) x (fun l=>(hTag h j l x hx).1))
  have hUAbs (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      ‖fderiv ℝ (fderiv ℝ (U h)) x‖≤∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3:=by
    rw [hUSec h x hx]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _=>(hTag h j l x hx).2))))
  have hPoint (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      c h+d • z∈Metric.closedBall (c h) (2*d):=by
    have hh:‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (mul_comm _ _)
  have hOffset (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      d • z∈Metric.closedBall (0:Plane) (2*d):=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,add_sub_cancel_left] using hPoint 0 z hz
  have hUDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (U 1)) (c 1+d • z)-fderiv ℝ (fderiv ℝ (U 0)) (c 0+d • z)‖≤
      ∑j:Fin n,∑l:Fin 4,Hd j l:=by
    rw [hUSec 1 _ (hPoint 1 z hz),hUSec 0 _ (hPoint 0 z hz),←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [norm_sub_rev]
    exact (hMean j n le_rfl (Ne.symm (Nat.ne_of_lt j.isLt)) t ht (hClock j)).2 l (d • z) (hOffset z hz)
  have hJets (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ContDiffAt ℝ 2 (F h) z ∧ HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h+d • z)) z ∧
      HasFDerivAt (fderiv ℝ (F h))
        (τ • ((fderiv ℝ (fderiv ℝ (U h)) (c h+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane))) z:=
    normalized_jets hd.ne' (U h) (c h) z (hUC2 h _ (hPoint h z hz))
  have hA (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (F h)) z‖≤A2:=by
    rw [(hJets h z hz).2.2.fderiv]
    exact scaled_second_norm hτ.le hd.le _ (hUAbs h _ (hPoint h z hz))
  have hD (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (F 1)) z-fderiv ℝ (fderiv ℝ (F 0)) z‖≤D2:=by
    have he:fderiv ℝ (fderiv ℝ (F 1)) z-fderiv ℝ (fderiv ℝ (F 0)) z=
        τ • ((fderiv ℝ (fderiv ℝ (U 1)) (c 1+d • z)-
          fderiv ℝ (fderiv ℝ (U 0)) (c 0+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane)):=by
      rw [(hJets 1 z hz).2.2.fderiv,(hJets 0 z hz).2.2.fderiv]
      ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,sub_apply,smul_sub]
    rw [he]
    exact scaled_second_norm hτ.le hd.le _ (hUDiff z hz)
  have hJBound (h:Fin 2):‖J h‖≤32*(τ*Scales.h L^Scales.beta q):=by
    simpa only [mul_assoc] using (hCenteredAt.2.2.1 h 0 h0).2
  have hJDiff:‖J 1-J 0‖≤B:=by
    have hh:=(hCenteredAt.2.2.2.1 0 h0).2
    change ‖fderiv ℝ (fun x=>F 0 x-F 1 x) 0‖≤B at hh
    rw [fderiv_fun_sub ((hJets 0 0 h0).1.differentiableAt (by norm_num))
      ((hJets 1 0 h0).1.differentiableAt (by norm_num)),norm_sub_rev] at hh
    exact hh
  refine ⟨hMom,?_,?_,(norm_nonneg _).trans (hA 0 0 h0),(norm_nonneg _).trans (hD 0 h0),
    (fun h=>⟨hCenteredAt.2.1 h,hJBound h⟩),hJDiff,?_⟩
  · intro h z hz
    exact ⟨(hJets h z hz).1,(hJets h z hz).2.1,
      ((((hJets h z hz).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt),hA h z hz⟩
  · intro z hz
    refine ⟨((hJets 1 z hz).1.sub (hJets 0 z hz).1),hD z hz,?_⟩
    rw [second_sub (hJets 0 z hz).1 (hJets 1 z hz).1]
    exact hD z hz
  · intro hn
    subst n
    refine ⟨by simp,by simp,by simp,?_⟩
    intro h
    funext z
    simp only [HierarchyNormalizedRemoteSplit.lower,Finset.range_zero,Finset.sum_empty,sub_self,smul_zero,Pi.zero_apply]

private theorem Loff_real_half (Y:Configuration):
    Loff Y=(1/2:ℝ) • (Y 0+Y 1-Y 2-Y 3):=by
  rw [Loff_apply,Complex.real_smul]
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

private theorem Loff_postcompose (J:Plane→L[ℝ]Plane)(Y:Configuration):
    Loff (fun i=>J (Y i))=J (Loff Y):=by
  simp only [Loff_real_half,map_smul,map_sub,map_add]

private theorem offset_remainder_comparison
    (F:Fin 2→Plane→Plane)(M B A2 D2:ℝ)
    (hC2:∀h z,z∈Metric.closedBall (0:Plane) 2→ContDiffAt ℝ 2 (F h) z)
    (hZero:∀h,F h 0=0)
    (hAbs:∀z∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (fderiv ℝ (F 1)) z‖≤A2)
    (hDiff:∀z∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (fderiv ℝ (F 1-F 0)) z‖≤D2)
    (hJ:‖fderiv ℝ (F 1) 0‖≤M)(hJD:‖fderiv ℝ (F 1) 0-fderiv ℝ (F 0) 0‖≤B)
    (Y:Fin 2→Configuration)(hY:∀h i,Y h i∈Metric.closedBall (0:Plane) 2):
    let J:=fun h=>fderiv ℝ (F h) 0
    let Q:=fun h=>F h-(fun z=>J h z)
    let chi:=fun h=>Loff (Y h)
    (∀h,projected (Y h) (F h)=J h (chi h)+projected (Y h) (Q h)) ∧
    ‖projected (Y 1) (Q 1)-projected (Y 0) (Q 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2 ∧
    ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      M*‖chi 1-chi 0‖+B*‖chi 0‖+4*A2*‖Y 1-Y 0‖+8*D2:=by
  dsimp only
  let J:=fun h=>fderiv ℝ (F h) 0
  let Q:=fun h=>F h-(fun z=>J h z)
  let chi:=fun h=>Loff (Y h)
  let G:=F 1-F 0
  have hz:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hA0:0≤A2:=(norm_nonneg _).trans (hAbs 0 hz)
  have hD0:0≤D2:=(norm_nonneg _).trans (hDiff 0 hz)
  have hQjet (h:Fin 2)(z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt (Q h) (fderiv ℝ (F h) z-J h) z:=
    ((hC2 h z hzz).differentiableAt (by norm_num)).hasFDerivAt.sub (J h).hasFDerivAt
  have hDQ (z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (F 1) z-J 1‖≤A2*‖z‖:=by
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>((hC2 1 w hw).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
      hAbs hz hzz
    simpa only [J,sub_zero] using hh
  have hShape (i:Fin 4):‖Q 1 (Y 1 i)-Q 1 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖:=by
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z hzz=>(hQjet 1 z hzz).differentiableAt)
      (fun z hzz=>by
        rw [(hQjet 1 z hzz).fderiv]
        have hn:‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hzz
        exact (hDQ z hzz).trans ((mul_le_mul_of_nonneg_left hn hA0).trans_eq (mul_comm _ _)))
      (hY 0 i) (hY 1 i)
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y 1-Y 0) i)
      (mul_nonneg (by norm_num) hA0))
  have hGC2 (z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):ContDiffAt ℝ 2 G z:=
    (hC2 1 z hzz).sub (hC2 0 z hzz)
  have hGFirst:fderiv ℝ G 0=J 1-J 0:=
    fderiv_fun_sub ((hC2 1 0 hz).differentiableAt (by norm_num)) ((hC2 0 0 hz).differentiableAt (by norm_num))
  have hGZero:G 0=0:=by simp only [G,Pi.sub_apply,hZero,sub_self]
  have hField (i:Fin 4):‖Q 1 (Y 0 i)-Q 0 (Y 0 i)‖≤D2*‖Y 0 i‖^2:=by
    have hh:=NeutralClusterVelocityTaylor.convex_remainder_bound (convex_closedBall (0:Plane) 2)
      hGC2 hDiff hz (hY 0 i)
    rw [hGFirst,hGZero,sub_zero,sub_zero] at hh
    have he:Q 1 (Y 0 i)-Q 0 (Y 0 i)=G (Y 0 i)-(J 1-J 0) (Y 0 i):=by
      dsimp only [Q,G,Pi.sub_apply,sub_apply]
      exact sub_sub_sub_comm _ _ _ _
    rw [he]
    exact hh
  have hEach (i:Fin 4):‖Q 1 (Y 1 i)-Q 0 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖+4*D2:=by
    have hn:‖Y 0 i‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hY 0 i
    have hs:‖Y 0 i‖^2≤4:=by nlinarith only [mul_self_le_mul_self (norm_nonneg _) hn]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hShape i) (hField i))).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs hD0).trans_eq (mul_comm _ _)))
  have hPi:‖fun i=>Q 1 (Y 1 i)-Q 0 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖+4*D2:=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hEach
  have hRem:‖projected (Y 1) (Q 1)-projected (Y 0) (Q 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2:=by
    change ‖Loff (fun i=>Q 1 (Y 1 i))-Loff (fun i=>Q 0 (Y 0 i))‖≤_
    rw [←map_sub]
    exact ((Loff.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_Loff_le_two (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hPi (by norm_num:(0:ℝ)≤2)))).trans_eq (by ring)
  have hSplit (h:Fin 2):projected (Y h) (F h)=J h (chi h)+projected (Y h) (Q h):=by
    have hf:F h=(fun z=>J h z)+Q h:=by
      funext z
      dsimp only [Q,Pi.add_apply,Pi.sub_apply]
      rw [←add_sub_assoc,add_sub_cancel_left]
    rw [hf,projected_add]
    exact congrArg (fun x=>x+projected (Y h) (Q h)) (Loff_postcompose (J h) (Y h))
  have hAff:‖J 1 (chi 1)-J 0 (chi 0)‖≤M*‖chi 1-chi 0‖+B*‖chi 0‖:=by
    have he:J 1 (chi 1)-J 0 (chi 0)=J 1 (chi 1-chi 0)+(J 1-J 0) (chi 0):=by
      rw [map_sub,sub_apply,sub_add_sub_cancel]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add ((J 1).le_opNorm _) ((J 1-J 0).le_opNorm _))).trans
      (add_le_add (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hJD (norm_nonneg _)))
  refine ⟨hSplit,hRem,?_⟩
  rw [hSplit 1,hSplit 0,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hAff hRem)).trans_eq (by ring)

private theorem normalized_lower_offset_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t:=by
  classical
  have hSecond:=(normalized_lower_second_at μ Φ G hMean hCentered hActual t ht hClock).2.2.2
  refine ⟨hMean,hCentered,hActual,hSecond,?_⟩
  dsimp only [NormalizedLowerOffsetData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let rem:=fun h=>F h-(fun z=>J h z)
  -- The physical and normalized weighted first integrals precede every mean.
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i:=hSecond.1 h i
  have hMeanScale (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):Y h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [hAxes h] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    change d⁻¹ • (b h n i-c h)=inverseConfiguration (p h) i
    rw [smul_sub,←(hMom h i).2.2,←hMeanScale h,←congrFun hRec i,add_sub_cancel_left]
  have hPoints (h:Fin 2)(i:Fin 4):Y h i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|(p h).1.1-1|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).1.1],by linarith [(hBox h).1.2]⟩
    have hU:|(p h).1.2.1|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).2.1.1],(hBox h).2.1.2⟩
    have hV:|(p h).1.2.2|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).2.2.1],(hBox h).2.2.2⟩
    rw [hY h]
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV (hOff h)).2.1 i
  have hChi (h:Fin 2):Loff (Y h)=chi h:=by
    rw [hY h]
    change (CenteredChart.axesCLM (pointsCLM (inverseTuple (p h)))).2=(p h).2.2
    rw [CenteredChart.axes_points]
    rfl
  have hPhysicalMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun i=>μ h n i t)=c h:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  have hQ:Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=by
    simp only [Q,HierarchyNthSourceGradientClock.shapeDifference,hPhysicalMean]
    change (∑i:Fin 4,‖(b 0 n i-c 0)-(b 1 n i-c 1)‖)/d=∑i:Fin 4,‖Y 0 i-Y 1 i‖
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  have hYfine:‖Y 1-Y 0‖≤Q:=by
    rw [norm_sub_rev,hQ]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg (Y 0 i-Y 1 i)))).mpr
    intro i
    exact Finset.single_le_sum (fun i _=>norm_nonneg (Y 0 i-Y 1 i)) (Finset.mem_univ i)
  have hC2 (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):ContDiffAt ℝ 2 (F h) z:=
    (hSecond.2.1 h z hz).1
  have hZero (h:Fin 2):F h 0=0:=(hSecond.2.2.2.2.2.1 h).1
  have hAbs (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ (fderiv ℝ (F 1)) z‖≤A2:=
    (hSecond.2.1 1 z hz).2.2.2
  have hDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ (fderiv ℝ (F 1-F 0)) z‖≤D2:=
    (hSecond.2.2.1 z hz).2.2
  have hJ:‖J 1‖≤32*(τ*Scales.h L^Scales.beta q):=(hSecond.2.2.2.2.2.1 1).2
  have hJD:‖J 1-J 0‖≤B:=hSecond.2.2.2.2.2.2.1
  have hCompare:=offset_remainder_comparison F (32*(τ*Scales.h L^Scales.beta q)) B A2 D2
    hC2 hZero hAbs hDiff hJ hJD Y hPoints
  change (∀h,projected (Y h) (F h)=J h (Loff (Y h))+projected (Y h) (rem h)) ∧
    ‖projected (Y 1) (rem 1)-projected (Y 0) (rem 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2 ∧
    ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      32*(τ*Scales.h L^Scales.beta q)*‖Loff (Y 1)-Loff (Y 0)‖+
        B*‖Loff (Y 0)‖+4*A2*‖Y 1-Y 0‖+8*D2 at hCompare
  have hA0:0≤A2:=hSecond.2.2.2.1
  have hPay:4*A2*‖Y 1-Y 0‖≤4*A2*Q:=
    mul_le_mul_of_nonneg_left hYfine (mul_nonneg (by norm_num) hA0)
  refine ⟨hMeanScale,hY,hChi,hQ,hYfine,?_,?_,?_⟩
  · intro h
    change projected (Y h) (F h)=J h (chi h)+projected (Y h) (rem h)
    rw [←hChi h]
    exact hCompare.1 h
  · exact hCompare.2.1.trans (add_le_add hPay le_rfl)
  · rw [hChi 1,hChi 0] at hCompare
    exact hCompare.2.2.trans (add_le_add (add_le_add le_rfl hPay) le_rfl)

/-- The actual observing n length, before projecting by p_n inverse. -/
private theorem hessian_mass {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (n : ℕ) :
    tau q L n*d q L n*(∑ j : Fin n,Gamma q L j/(max (R L n) (R L j)/2)^3) ≤
      16*(positionRatio q L n)^3 := by
  have hp : 0 < positionRatio q L n := positionRatio_pos q L n
  have hRaw := ActualCoarseFineObserverSharpPayment.fine_hessian_weight hq hL (k:=n) (n:=n) le_rfl
  have hEq : (tau q L n/R L n)*(d q L n)^2*
      (∑ j : Fin n,Gamma q L j/(max (R L n) (R L j)/2)^3) =
      positionRatio q L n*(tau q L n*d q L n*
        (∑ j : Fin n,Gamma q L j/(max (R L n) (R L j)/2)^3)) := by
    unfold positionRatio
    ring
  rw [hEq] at hRaw
  apply (mul_le_mul_iff_right₀ hp).mp
  exact hRaw.trans_eq (by ring)

/-- Actual same-offset physical Hessian differences retain p_n cubed. -/
private theorem literal_hessian_sums_payment {q L Cy E:ℝ}(hq:3≤q)(hL:Real.log 8≤L)
    (hCy:0≤Cy)(hE:0≤E)(n:ℕ)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (Cc:ℕ→ℝ)(Dy D:Fin n→Fin 4→ℝ)
    (hCc:∀j:Fin n,Cc j≤E)(hSelf:Cc n=0)
    (hDy:∀j l,Dy j l≤Cy*E)(hD:∀j l,0≤D j l ∧ D j l≤E):
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let p:=Scales.positionRatio q L n
    let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
    let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
      (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
        (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
    τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)≤128*p^3 ∧
    τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)≤(46080+1536*Cy)*p^3*E:=by
  classical
  dsimp only
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  have hτ:0≤τ:=(Scales.tau_pos q L n).le
  have hd:0≤d:=(Scales.d_pos q L n).le
  have hR (j:ℕ):0<Scales.R L j:=Scales.R_pos L j
  have hell (j:Fin n):0<ell j:=div_pos ((hR n).trans_le (le_max_left _ _)) (by norm_num)
  have hRj (j:Fin n):Scales.R L j≤2*ell j:=by
    dsimp only [ell]
    linarith only [le_max_right (Scales.R L n) (Scales.R L j)]
  have hdEll (j:Fin n):Scales.d q L j≤ell j/4:=by
    have hh:=(div_le_iff₀ (hR j)).mp (Scales.positionRatio_le_one_eighth hq hL j)
    linarith only [hh,hRj j]
  have haEll (j:Fin n):Scales.a q L j≤ell j/4:=
    (show Scales.a q L j≤Scales.d q L j from by
      simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hη j) (Scales.d_pos q L j).le).trans (hdEll j)
  have hCoeff (j:Fin n):8448*(Scales.a q L j)^2/(ell j)^5≤528/(ell j)^3:=by
    have hs:(Scales.a q L j)^2≤(ell j/4)^2:=pow_le_pow_left₀ (Scales.a_pos q L j).le (haEll j) 2
    have hh:=mul_le_mul_of_nonneg_right hs (show 0≤8448/(ell j)^5 from
      div_nonneg (by norm_num) (pow_pos (hell j) 5).le)
    calc
      _=(Scales.a q L j)^2*(8448/(ell j)^5):=by ring
      _≤(ell j/4)^2*(8448/(ell j)^5):=hh
      _=528/(ell j)^3:=by field_simp;ring
  have hW (j:Fin n)(l:Fin 4):
      Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l≤ell j*(2+Cy/4)*E:=by
    rw [hSelf,mul_zero,zero_add]
    have h1:=mul_le_mul_of_nonneg_left (hCc j) (hR j).le
    have h2:=mul_le_mul_of_nonneg_left (hDy j l) (Scales.d_pos q L j).le
    have h3:=mul_le_mul_of_nonneg_right (hRj j) hE
    have h4:=mul_le_mul_of_nonneg_right (hdEll j) (mul_nonneg hCy hE)
    exact (add_le_add (h1.trans h3) (h2.trans h4)).trans_eq (by ring)
  have hRow (j:Fin n)(l:Fin 4):Hd j l≤(Scales.Gamma q L j/(ell j)^3)*(720+24*Cy)*E:=by
    have hw:=mul_le_mul_of_nonneg_left (hW j l) (show 0≤96/(ell j)^4 by positivity)
    have hv:=mul_le_mul (hCoeff j) (hD j l).2 (hD j l).1 (div_nonneg (by norm_num) (pow_pos (hell j) 3).le)
    exact (mul_le_mul_of_nonneg_left (add_le_add hw hv) (Scales.Gamma_pos q L j).le).trans_eq
      (by field_simp;ring)
  have hSum:(∑j:Fin n,∑l:Fin 4,Hd j l)≤
      (4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3):=by
    calc
      _≤∑j:Fin n,∑_l:Fin 4,(Scales.Gamma q L j/(ell j)^3)*(720+24*Cy)*E:=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun l _=>hRow j l))
      _=(4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
  have hMass := hessian_mass hq hL n
  refine ⟨?_,?_⟩
  · calc
      _=8*(τ*d*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3)):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [τ,d,ell]
        ring
      _≤8*(16*(Scales.positionRatio q L n)^3):=mul_le_mul_of_nonneg_left hMass (by norm_num)
      _=128*(Scales.positionRatio q L n)^3:=by ring
  · calc
      _≤τ*d*((4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3)):=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg hτ hd)
      _=(4*(720+24*Cy)*E)*(τ*d*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3)):=by ring
      _≤(4*(720+24*Cy)*E)*(16*(Scales.positionRatio q L n)^3):=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _=(46080+1536*Cy)*(Scales.positionRatio q L n)^3*E:=by ring

private def SharpNormalizedLowerData (q L κ Λ Cy:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  A2≤128*pn^3 ∧ D2≤(46080+1536*Cy)*pn^3*E ∧ B≤135168*A*(5+4*Cy)*E ∧
  ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
    32*A*‖chi 1-chi 0‖+135168*A*(5+4*Cy)*E*‖chi 0‖+
      512*pn^3*Q+(368640+12288*Cy)*pn^3*E

private theorem normalized_lower_sharp_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    SharpNormalizedLowerData q L κ Λ Cy μ n Φ G t:=by
  classical
  have hOld:=normalized_lower_offset_at μ Φ G hMean hCentered hActual t ht hClock hBox hOff hAxes
  refine ⟨hMean,hCentered,hActual,hOld.2.2.2.1,hOld.2.2.2.2,?_⟩
  dsimp only [SharpNormalizedLowerData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hRow:=(hActual t ht hClock).1
  have hE:0≤E:=hRow.2.2.2.2.2.2.2.2.1
  have hCc (j:Fin n):Cc j≤E:=(hRow.2.2.2.2.2.1 j).1
  have hSelf:Cc n=0:=by dsimp only [Cc];rw [HierarchyAlignedPositions.aligned_self,norm_zero]
  have hDy (j:Fin n)(l:Fin 4):Dy j l≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left (hRow.2.2.2.2.2.1 j).2 hCy)
  have hD (j:Fin n)(l:Fin 4):0≤D j l ∧ D j l≤E:=hRow.2.2.2.2.1 j l
  have hCaps:=literal_hessian_sums_payment hq hL hCy hE n hη Cc
    (fun j l=>Dy j l) D hCc hSelf hDy hD
  have hA:A2≤128*pn^3:=hCaps.1
  have hDiff:D2≤(46080+1536*Cy)*pn^3*E:=hCaps.2
  have hB:B≤135168*A*(5+4*Cy)*E:=by
    have hBWeighted:=(hCentered t ht hClock).2.2.2.2.2.2.2.1
    have hGraph:=hRow.2.2.2.2.2.2.1
    have hWeighted:=hRow.2.2.2.2.2.2.2.1
    have hh:=mul_le_mul_of_nonneg_left (hWeighted.trans hGraph)
      (show 0≤135168*τ*Scales.h L^Scales.beta q from mul_nonneg
        (mul_nonneg (by norm_num) (Scales.tau_pos q L n).le)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    change _≤135168*τ*Scales.h L^Scales.beta q*((5+4*Cy)*E) at hh
    exact hBWeighted.trans (hh.trans_eq (by dsimp only [A];ring))
  have hOffset:=hOld.2.2.2.2
  have hQ0:0≤Q:=by
    change 0≤HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    rw [hOffset.2.2.2.1]
    exact Finset.sum_nonneg (fun i _=>norm_nonneg _)
  have hFull:‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      32*A*‖chi 1-chi 0‖+B*‖chi 0‖+4*A2*Q+8*D2:=hOffset.2.2.2.2.2.2.2
  have hBTerm:B*‖chi 0‖≤135168*A*(5+4*Cy)*E*‖chi 0‖:=
    mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hATerm:4*A2*Q≤512*pn^3*Q:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num:(0:ℝ)≤4)) hQ0).trans_eq (by ring)
  have hDTerm:8*D2≤(368640+12288*Cy)*pn^3*E:=
    (mul_le_mul_of_nonneg_left hDiff (by norm_num:(0:ℝ)≤8)).trans_eq (by ring)
  exact ⟨hA,hDiff,hB,hFull.trans (add_le_add
    (add_le_add (add_le_add le_rfl hBTerm) hATerm) hDTerm)⟩


open ClusterCorrectedTransport SourceNormalizationJetsC1
private def SharpNativeLowerData (q L κ Λ Cy:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  (∀h,m h=d⁻¹ • c h) ∧
  (∀h,Yn h=HierarchyAlignedPositions.normalizedPosition q L b h n) ∧
  (∀h,F h=H h) ∧
  ‖projected (Yn 1) (H 1)-projected (Yn 0) (H 0)‖≤
    32*A*‖chi 1-chi 0‖+135168*A*(5+4*Cy)*E*‖chi 0‖+
      512*pn^3*Q+(368640+12288*Cy)*pn^3*E

private theorem native_lower_sharp_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    SharpNormalizedLowerData q L κ Λ Cy μ n Φ G t ∧
    SharpNativeLowerData q L κ Λ Cy μ n Φ G t:=by
  have hOld:=normalized_lower_sharp_at hq hL hCy μ Φ G hMean hCentered hActual hη t ht hClock hBox hOff hAxes
  refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,hOld.2.2.2.2.2,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  have hSecond:=hOld.2.2.2.1
  have hOffset:=hOld.2.2.2.2.1
  have hMom:=hSecond.1
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  have hCenters (h:Fin 2)(i:Fin 4):y h i=center (density d 1 (μ h n i t)):=by
    change center (density d 1 (μ h n i (time 0 τ u)))=_
    rw [hTime]
  have hNativeMean (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m]
    rw [hCenters h 0,hCenters h 1,hCenters h 2,hCenters h 3]
    exact hOffset.1 h
  have hY (h:Fin 2):Yn h=Y h:=by
    funext i
    dsimp only [Yn]
    rw [hCenters h i,hNativeMean h]
    change center (density d 1 (μ h n i t))-d⁻¹ • c h=d⁻¹ • (b h n i-c h)
    rw [(hMom h i).2.2,smul_sub]
  have hFrozen (h:Fin 2):F h=H h:=by
    funext z
    dsimp only [F,H,HierarchyNormalizedRemoteSplit.centered,U]
    rw [hTime,hNativeMean h,smul_smul,mul_inv_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  refine ⟨hNativeMean,hY,hFrozen,?_⟩
  have hBound:=hOld.2.2.2.2.2.2.2.2
  change ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤_ at hBound
  rw [←hY 1,←hY 0,hFrozen 1,hFrozen 0] at hBound
  exact hBound

private theorem lower_scalar_sharp_payment {A Cy E p B age Q:ℝ} {chi0 chi1 xi Dl:Plane}
    (hp:0<p)(hA:0≤A)(hCy:0≤Cy)(hE:0≤E)
    (hDelta:chi1-chi0=p • xi)(hQuiet:‖chi0‖≤p*B*age)
    (hLower:‖Dl‖≤32*A*‖chi1-chi0‖+135168*A*(5+4*Cy)*E*‖chi0‖+
      512*p^3*Q+(368640+12288*Cy)*p^3*E):
    ‖p⁻¹ • Dl‖≤32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*age+
      512*p^2*Q+(368640+12288*Cy)*p^2*E:=by
  have hNorm:‖chi1-chi0‖=p*‖xi‖:=by rw [hDelta,norm_smul,Real.norm_of_nonneg hp.le]
  have hc:0≤135168*A*(5+4*Cy)*E:=by positivity
  have hInside:‖Dl‖≤32*A*(p*‖xi‖)+135168*A*(5+4*Cy)*E*(p*B*age)+
      512*p^3*Q+(368640+12288*Cy)*p^3*E:=by
    rw [hNorm] at hLower
    exact hLower.trans (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQuiet hc)) le_rfl) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left hInside (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

private def SharpNativeXiData (q L κ Λ Cy Cevt:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let B:=Cevt*p^2
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let xi:=p⁻¹ • (chi 1-chi 0)
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  let Dl:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let A:=τ*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  chi 1-chi 0=p • xi ∧ ‖chi 0‖≤p*B*u ∧ 0≤u ∧ 0≤B ∧
  B≤Cevt*A ∧ p^2*B*u≤1 ∧
  ‖p⁻¹ • Dl‖≤32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*u+
    512*p^2*Q+(368640+12288*Cy)*p^2*E

private theorem native_lower_xi_sharp_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0
      (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n))):
   MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    SharpNormalizedLowerData q L κ Λ Cy μ n Φ G t ∧
    SharpNativeLowerData q L κ Λ Cy μ n Φ G t ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    SharpNativeXiData q L κ Λ Cy Cevt μ n Φ G t:=by
  have hOld:=native_lower_sharp_at hq hL hCy μ Φ G hMean hCentered hActual hη t ht hClock hBox hOff hAxes
  refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2,hScaled,?_⟩
  let τ:=Scales.tau q L n
  let p:=Scales.positionRatio q L n
  let B:=Cevt*p^2
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let xi:=p⁻¹ • (chi 1-chi 0)
  let A:=τ*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hs:t/τ∈Icc (-(0/τ)) (T/τ):=by
    simpa only [zero_div,neg_zero] using
      (show t/τ∈Icc (0:ℝ) (T/τ) from
        ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).2 ht.2⟩)
  have hAt:=hScaled (t/τ) hs
  have hTimeRaw:time 0 (Scales.tau q L n) (t/τ)=t:=hTime
  simp only [hTimeRaw,zero_div,zero_add] at hAt
  have hDelta:chi 1-chi 0=p • xi:=hAt.1
  have hQuiet:‖chi 0‖≤p*B*(t/τ):=hAt.2.1
  have hE:0≤E:=(hActual t ht hClock).1.2.2.2.2.2.2.2.2.1
  refine ⟨hDelta,hQuiet,hAt.2.2.1,hAt.2.2.2.1,hAt.2.2.2.2.1,hAt.2.2.2.2.2.1,?_⟩
  exact lower_scalar_sharp_payment (Scales.positionRatio_pos q L n)
    (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hCy hE hDelta hQuiet
    hOld.2.2.2.2.2.2.2.2.2


open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyNormalizedRemoteSplit
open SelectedFineUpperOffsetAffineHelper
private theorem upper_scalar_xi_payment {p M10 M11 M20 M21 B age:ℝ}{chi0 chi1 xi Du:Plane}
    (hp:0<p)(hM10:0≤M10)(hM11:0≤M11)
    (hDelta:chi1-chi0=p • xi)(hQuiet:‖chi0‖≤p*B*age)
    (hUpper:‖Du‖≤M11*‖chi1-chi0‖+(M10+M11)*‖chi0‖+8*p*(M20+M21)):
    ‖p⁻¹ • Du‖≤M11*‖xi‖+(M10+M11)*B*age+8*(M20+M21):=by
  have hNorm:‖chi1-chi0‖=p*‖xi‖:=by rw [hDelta,norm_smul,Real.norm_of_nonneg hp.le]
  have hInside:‖Du‖≤M11*(p*‖xi‖)+(M10+M11)*(p*B*age)+8*p*(M20+M21):=by
    rw [hNorm] at hUpper
    exact hUpper.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQuiet (add_nonneg hM10 hM11))) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left hInside (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

/-- OUTPUT only: the native upper term of the genuine fine-xi vector jet,
with the actual original-age scaling identities and OWN current tails. -/
private def FineUpperXiData (q L Cevt:ℝ)(n:ℕ)(N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ)(Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let u:=t/τ
  let pn:=Scales.positionRatio q L n
  let Bn:=Cevt*pn^2
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let yc:=fun h i=>center (density d 1 (μ h n i t))
  let mc:=fun h=>Vortex.centroid (yc h 0) (yc h 1) (yc h 2) (yc h 3)
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
  let xi:=pn⁻¹ • (chi 1-chi 0)
  let Du:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  (∀h i,y h i=yc h i) ∧ (∀h,m h=mc h) ∧
  (∀h,Yn h=(fun i=>yc h i-mc h)) ∧
  chi 1-chi 0=pn • xi ∧ ‖chi 0‖≤pn*Bn*u ∧ 0≤u ∧ 0≤Bn ∧
  Bn≤Cevt*(τ*Scales.h L^Scales.beta q) ∧ pn^2*Bn*u≤1 ∧
  (∀h,0≤M1 h) ∧
  ‖pn⁻¹ • Du‖≤M1 1*‖xi‖+(M1 0+M1 1)*Bn*u+8*(M2 0+M2 1)

/-- PRIVATE packet consumer: both actual Taylor cores and signed tails were
already produced from original inputs; no field or tail bound is an oracle. -/
private theorem fine_upper_xi_from_actual {q L δ S Cscaled Cevt t:ℝ}{n:ℕ}{N:Fin 2→ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Z:Fin 2→Plane)(Φ:Fin 2→ℝ→ℝ)
    (hOld:FineUpperOffsetData q L δ n N μ t Z Φ)
    (hs:t/Scales.tau q L n∈Icc (0:ℝ) S)
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ):
    FineUpperOffsetData q L δ n N μ t Z Φ ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ ∧
    FineUpperXiData q L Cevt n N μ t Φ:=by
  refine ⟨hOld,hScaled,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let u:=t/τ
  let pn:=Scales.positionRatio q L n
  let Bn:=Cevt*pn^2
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let yc:=fun h i=>center (density d 1 (μ h n i t))
  let mc:=fun h=>Vortex.centroid (yc h 0) (yc h 1) (yc h 2) (yc h 3)
  let Yc:=fun h i=>yc h i-mc h
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let F:=fun (h:Fin 2)(z:Plane)=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
  let xi:=pn⁻¹ • (chi 1-chi 0)
  let Du:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  -- ENTIRE actual original-input packet, including moments and true jets, is retained first.
  have hCores:=hOld.1
  have hMom (h:Fin 2):=(hCores h).2.1
  have hMean (h:Fin 2):mc h=d⁻¹ • c h n:=(hCores h).2.2.2.1
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  have hCenters (h:Fin 2)(i:Fin 4):y h i=yc h i:=by
    change center (density d 1 (μ h n i (time 0 τ u)))=_
    rw [hTime]
  have hMeanNative (h:Fin 2):m h=mc h:=by
    dsimp only [m,mc]
    rw [hCenters h 0,hCenters h 1,hCenters h 2,hCenters h 3]
  have hYn (h:Fin 2):Yn h=Yc h:=by
    funext i
    dsimp only [Yn,Yc]
    rw [hCenters h i,hMeanNative h]
  have hField (h:Fin 2):H h=F h:=by
    change HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)=F h
    rw [hMeanNative h]
    exact hOld.2.2.2.2.2.1 h
  have hUpper:‖Du‖≤M1 1*‖chi 1-chi 0‖+(M1 0+M1 1)*‖chi 0‖+8*pn*(M2 0+M2 1):=by
    dsimp only [Du]
    rw [hYn 1,hYn 0,hField 1,hField 0]
    exact hOld.2.2.2.2.2.2
  have hM1 (h:Fin 2):0≤M1 h:=by
    have hCore:TaylorCore d τ R (M1 h) (M2 h) (U h) (c h n):=(hCores h).2.2.2.2.2.2.2.1
    exact (norm_nonneg _).trans ((hCore.2.2.2 0 (by simp)).2.2.1)
  have hTimeRaw:time 0 (Scales.tau q L n) u=t:=hTime
  have hAt:=hScaled u (by simpa only [zero_div,neg_zero] using hs)
  simp only [hTimeRaw,zero_div,zero_add] at hAt
  have hDelta:chi 1-chi 0=pn • xi:=hAt.1
  have hQuiet:‖chi 0‖≤pn*Bn*u:=hAt.2.1
  refine ⟨hCenters,hMeanNative,hYn,hDelta,hQuiet,hAt.2.2.1,hAt.2.2.2.1,
    hAt.2.2.2.2.1,hAt.2.2.2.2.2.1,hM1,?_⟩
  exact upper_scalar_xi_payment (Scales.positionRatio_pos q L n) (hM1 0) (hM1 1) hDelta hQuiet hUpper

open TransportMoment

private def FineScaledOffsetData (q L t tinObs sObs:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  (∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u n N (Ω h) (μ h)) ∧
  (∀h,HasDerivAt (χ h) (projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)) sObs) ∧
  HasDerivAt ξ rhs sObs ∧ deriv ξ sObs=rhs

private theorem fine_scaled_offset_at {q L T t tinObs sObs:ℝ} {n N:ℕ}
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t):
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n)):=by
  refine ⟨hJets,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let r:=fun h=>projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  have hAt:=hJets (Fin.last n) t ht
  have hObserved:=(hAt.2 tinObs sObs hObs).1
  have hChi (h:Fin 2):HasDerivAt (χ h) (r h) sObs:=by
    let proj:Parameters→L[ℝ]Plane:=
      (ContinuousLinearMap.snd ℝ ℝ Plane).comp
        (ContinuousLinearMap.snd ℝ SourceShapeProjection.Shape (ℝ×Plane))
    have hh:=proj.hasFDerivAt.comp_hasDerivAt sObs (hObserved h).1
    apply hh.congr_deriv
    change (τ/τ) • r h=r h
    rw [div_self (Scales.tau_pos q L n).ne',one_smul]
  have hSplit:r 1-r 0=Dl+Du+Loff (e 1-e 0):=by
    rw [map_sub]
    dsimp only [r,Dl,Du]
    rw [add_sub_add_comm,add_sub_add_comm]
  have hXi:HasDerivAt ξ rhs sObs:=by
    have hh:=((hChi 1).sub (hChi 0)).const_smul p⁻¹
    simpa only [hSplit,Pi.smul_apply,Pi.sub_apply,ξ,rhs] using! hh
  exact ⟨hAt.1,hChi,hXi,hXi.deriv⟩


/-- Only the genuine physical unit-time bound pays the quiet-offset column. -/
private theorem unit_clock_payment {q L t:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (ht0:0≤t) (ht1:t≤1) (n:ℕ):
    (Scales.tau q L n*Scales.h L^Scales.beta q)*(t/Scales.tau q L n)≤1:=by
  have hL0:0≤L:=(le_of_lt (Real.log_pos (by norm_num: (1:ℝ)<8))).trans hL
  have hh:Scales.h L≤1:=by
    rw [Scales.h,Real.exp_le_one_iff]
    exact neg_nonpos.mpr hL0
  have hPower:Scales.h L^Scales.beta q≤1:=
    Real.rpow_le_one (Scales.h_pos L).le hh (Scales.beta_pos hq).le
  calc
    _=Scales.h L^Scales.beta q*t:=by field_simp [(Scales.tau_pos q L n).ne']
    _≤t:=mul_le_of_le_one_left ht0 hPower
    _≤1:=ht1

private theorem lower_small_columns {A Cy E p B age Q:ℝ} {xi Dl:Plane}
    (hCy:0≤Cy) (hE:0≤E) (hQ:0≤Q)
    (hBp:p^2≤B) (hAge:A*age≤1)
    (hLower:‖p⁻¹ • Dl‖≤32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*age+
      512*p^2*Q+(368640+12288*Cy)*p^2*E):
    ‖p⁻¹ • Dl‖≤32*A*‖xi‖+512*B*Q+(1044480+552960*Cy)*B*E:=by
  have hB:0≤B:=(sq_nonneg p).trans hBp
  have hQuiet:135168*A*(5+4*Cy)*E*B*age≤135168*(5+4*Cy)*B*E:=by
    calc
      _=(135168*(5+4*Cy)*B*E)*(A*age):=by ring
      _≤_:=mul_le_of_le_one_right (by positivity) hAge
  have hShape:512*p^2*Q≤512*B*Q:=by gcongr
  have hCoarse:(368640+12288*Cy)*p^2*E≤(368640+12288*Cy)*B*E:=by gcongr
  exact (hLower.trans (add_le_add (add_le_add (add_le_add le_rfl hQuiet) hShape) hCoarse)).trans_eq (by ring)


open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedAlignedMeanC1
def budget (q L t tinObs sObs κ Λ Cy Cevt Cc : ℝ) (n N : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) : ℝ :=
  let τ := Scales.tau q L n
  let p := Scales.positionRatio q L n
  let age := t/τ
  let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time tinObs τ sObs)).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time tinObs τ sObs)).2.2)
  let A := τ*Scales.h L^Scales.beta q
  let B := Cevt*p^2
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  let b := fun h j i => center (μ h j i t)
  let c := fun h j => Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let omega := fun h j => ClusterEnergy.vorticity (fun i => Scales.Gamma q L j*strength i) (μ h j · t)
  let impulse := fun h j => ∫ x : Plane,omega h j x • x
  let cost := fun h j => ‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑ i : Fin 4,variance (μ h j i t)
  let J := Finset.Ico (n+1) (N+1)
  let M1 := fun h => 16*(τ/(Scales.R L n)^3)*(∑ j∈J,‖impulse h j‖)+
    96*(τ/(Scales.R L n)^4)*(∑ j∈J,Scales.Gamma q L j*cost h j)
  let M2 := fun h => 96*(τ/(Scales.R L n)^3)*(∑ j∈J,‖impulse h j‖)+
    768*(τ/(Scales.R L n)^4)*(∑ j∈J,Scales.Gamma q L j*cost h j)
  (32*A*‖xi‖+2048*Cc*B*F+(1044480+552960*Cy)*B*E)+
    (M1 1*‖xi‖+(M1 0+M1 1)*B*age+8*(M2 0+M2 1))+
    128*p^2*(Scales.eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)

theorem at_query {q L δ rn T t tinObs sObs κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt Cc : ℝ} {n N : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hUnit : T ≤ 1) (hCevt : 1 ≤ Cevt) (hCy : 0 ≤ Cy)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hMean : MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered : CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hEta : ∀ j : Fin n,Scales.eta q L j ≤ 1) (ht : t ∈ Ioo (0:ℝ) T)
    (hClock : ∀ j : Fin n,t/Scales.tau q L j ≤ τStar)
    (hBox : ∀ h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox)
    (hOff : ∀ h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16)
    (hAxes : ∀ h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (hScaled : ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (Z : Fin 2 → Plane) (hUpper : FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)))
    (hSharp : SelectedSharpFinePatchData q L rn T n N Ω μ)
    (hObs : time tinObs (Scales.tau q L n) sObs=t) :
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ ∧
    ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)) ∧
    SelectedSharpFinePatchData q L rn T n N Ω μ ∧
    let xi := fun s => (Scales.positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time tinObs (Scales.tau q L n) s)).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time tinObs (Scales.tau q L n) s)).2.2)
    ∃ v : Plane, HasDerivAt xi v sObs ∧ deriv xi sObs=v ∧
      ‖v‖ ≤ budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G ∧
      ∀ ε > 0,∀ᶠ h : ℝ in 𝓝[>] 0,(‖xi (sObs+h)‖-‖xi sObs‖)/h <
        budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G+ε := by
  obtain ⟨_,_,_,_,_,_,_,_,hLower⟩ := native_lower_xi_sharp_at
    hq hL hCy μ Φ G hMean hCentered hActual hEta t (Ioo_subset_Icc_self ht) hClock hBox hOff hAxes hScaled
  have hs : t/Scales.tau q L n ∈ Icc (0:ℝ) (T/Scales.tau q L n) :=
    ⟨div_nonneg ht.1.le (Scales.tau_pos q L n).le,(div_le_div_iff_of_pos_right (Scales.tau_pos q L n)).mpr ht.2.le⟩
  obtain ⟨_,_,hUpperXi⟩ := fine_upper_xi_from_actual μ Z (Φ (Fin.last n)) hUpper hs hScaled
  have hRaw := fine_scaled_offset_at Ω μ Φ hJets ht hObs
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let p:=Scales.positionRatio q L n
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (TransportMoment.centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  let A:=τ*Scales.h L^Scales.beta q
  let Bn:=Cevt*p^2
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=fun h=>16*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    96*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let M2:=fun h=>96*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    768*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let Bl:=32*A*‖ξ sObs‖+512*Bn*Q+(1044480+552960*Cy)*Bn*E
  let Bu:=M1 1*‖ξ sObs‖+(M1 0+M1 1)*Bn*u+8*(M2 0+M2 1)
  let Bp:=128*p^2*(Scales.eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hXi:HasDerivAt ξ rhs sObs:=hRaw.2.2.2.1
  have hXiAt:ξ sObs=p⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2):=by
    dsimp only [ξ,χ]
    rw [hObs]
  have hE:0≤E:=(hActual t (Ioo_subset_Icc_self ht) hClock).1.2.2.2.2.2.2.2.2.1
  have hQ:0≤Q:=div_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Scales.d_pos q L n).le
  have hBn:p^2≤Bn:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCevt (sq_nonneg p)
  have hClockPaid:A*u≤1:=unit_clock_payment hq hL ht.1.le (ht.2.le.trans hUnit) n
  have hLraw:‖p⁻¹ • Dl‖≤32*A*‖ξ sObs‖+135168*A*(5+4*Cy)*E*Bn*u+
      512*p^2*Q+(368640+12288*Cy)*p^2*E:=by
    rw [hXiAt]
    exact hLower.2.2.2.2.2.2
  have hLpaid:‖p⁻¹ • Dl‖≤Bl:=lower_small_columns hCy hE hQ hBn hClockPaid hLraw
  have hUpaid:‖p⁻¹ • Du‖≤Bu:=by
    dsimp only [Bu]
    rw [hXiAt]
    exact hUpperXi.2.2.2.2.2.2.2.2.2.2
  have hPpaid:‖p⁻¹ • Loff (e 1-e 0)‖≤Bp:=hSharp t ht
  have hPrice:‖rhs‖≤Bl+Bu+Bp:=by
    dsimp only [rhs]
    rw [smul_add,smul_add]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hLpaid hUpaid) hPpaid)
  have hShape:512*Bn*Q≤2048*Cc*Bn*‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖:=by
    have hh:=mul_le_mul_of_nonneg_left (hFine t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2
      (show 0≤512*Bn from mul_nonneg (by norm_num) ((sq_nonneg p).trans hBn))
    exact hh.trans_eq (by ring)
  have hFinal:‖rhs‖≤budget q L t tinObs sObs κ Λ Cy Cevt Cc n N μ Φ G:=
    hPrice.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hShape) le_rfl) le_rfl) le_rfl)
  refine ⟨hJets,hMean,hCentered,hActual,hFine,hScaled,hUpper,hSharp,rhs,hXi,hXi.deriv,hFinal,?_⟩
  intro ε hε
  have hShift:HasDerivAt (fun h=>ξ (sObs+h)) rhs 0:=by
    have hAt:HasDerivAt ξ rhs (sObs+id (0:ℝ)):=by simpa only [id_eq,add_zero] using hXi
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le
    (s:=Ioi (0:ℝ)) (lt_add_of_pos_right ‖rhs‖ hε)
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  have hRawSlope:(‖ξ (sObs+h)‖-‖ξ sObs‖)/h<‖rhs‖+ε:=by
    simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using hh
  exact hRawSlope.trans_le (add_le_add hFinal le_rfl)

end EulerLean.Patch.ReceiverFineSharpImpulse
