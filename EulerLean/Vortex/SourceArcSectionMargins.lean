import EulerLean.Vortex.SourceSectionRadius
import EulerLean.Vortex.SourceSectionRadiusBounds
import EulerLean.Vortex.SourceArcCenteredReference
import EulerLean.Vortex.GlobalOutgoing
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform literal outgoing-section margins on the SAME reference orbit

Source PDF pp.35--36,60--61. Original branch data and the actual isolated
ODE derive the unique reference crossing. The section is the literal
R=2*norm(z)*norm(w), not a substituted squared section. Genuine chain
rule and derivative uniqueness identify its actual centered-field rate on
EVERY common rotation of the SAME original orbit. Compactness then gives
ONE positive band, spatial tolerance, differential cap and value margin
before every rotation/query/current history. A genuine reference speed
bound gives its Lipschitz constant. No section-rate, crossing, margin,
phase choice, actual Euler closeness or nonexit is an incoming oracle.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcSectionMargins
open Set Filter Intrinsic ConfigurationField
open scoped Topology

private theorem reference_radius (q : Circle) (u : ℝ→VortexState) :
    (fun t=>SourceSectionRadius.radius (SourceArcCenteredReference.reference q u t))=
      (fun t=>Intrinsic.R (u t).1 (u t).2) := by
  funext t
  exact (SourceSectionRadius.radius_rotation q _).trans (SourceSectionRadius.radius_central _ _)

private theorem reference_rate (q : Circle) {u : ℝ→VortexState} {t g : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t) (hfree : u t∈Vortex.collisionFree)
    (hr : HasDerivAt (fun s=>Intrinsic.R (u s).1 (u s).2) g t) :
    SourceSectionRadius.rate (SourceArcCenteredReference.reference q u t)=g := by
  have hRef:=SourceArcCenteredReference.properties q hu hfree
  have hRad:=(SourceSectionRadius.contDiffAt_radius hRef.1).differentiableAt
    (by simp)
  have hJet:=hRad.hasFDerivAt.comp_hasDerivAt t hRef.2.2
  change HasDerivAt (fun s=>SourceSectionRadius.radius (SourceArcCenteredReference.reference q u s))
    (SourceSectionRadius.rate (SourceArcCenteredReference.reference q u t)) t at hJet
  rw [reference_radius] at hJet
  exact hJet.unique hr

private theorem continuous_reference {u : ℝ→VortexState} {tlo thi:ℝ}
    (hu : ContinuousOn u (Icc tlo thi)) :
    Continuous (fun p:Icc tlo thi × Circle=>SourceArcCenteredReference.reference p.2 u p.1) := by
  have hU : Continuous (fun p:Icc tlo thi × Circle=>u p.1):=
    (continuousOn_iff_continuous_domRestrict.mp hu).comp continuous_fst
  apply continuous_pi
  intro i
  have hQ : Continuous (fun p:Icc tlo thi × Circle=>(p.2:ℂ)):=
    continuous_subtype_val.comp continuous_snd
  fin_cases i
  · simpa [SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,
      ConfigurationField.centralState,CenteredGeometry.points,rotation_apply,Pi.mul_apply] using! (hQ.mul hU.fst)
  · convert! (hQ.mul hU.fst).neg using 1
    funext p
    simp [SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,
      ConfigurationField.centralState,CenteredGeometry.points,rotation_apply]
  · simpa [SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,
      ConfigurationField.centralState,CenteredGeometry.points,rotation_apply,Pi.mul_apply] using! (hQ.mul hU.snd)
  · convert! (hQ.mul hU.snd).neg using 1
    funext p
    simp [SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,
      ConfigurationField.centralState,CenteredGeometry.points,rotation_apply]


theorem reference_band {a Rout:ℝ} (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree:∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout:Intrinsic.R (u 0).1 (u 0).2<Rout) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ b>0,b<Ta ∧b<1 ∧∃ m>0,∃ margin>0,∀q:Circle,
      (∀t∈Icc (0:ℝ) (Ta-b),SourceSectionRadius.radius (SourceArcCenteredReference.reference q u t)-Rout≤-2*margin) ∧
      2*margin≤SourceSectionRadius.radius (SourceArcCenteredReference.reference q u (Ta+b))-Rout ∧
      ∀t∈Icc (Ta-b) (Ta+b),4*m<SourceSectionRadius.rate (SourceArcCenteredReference.reference q u t) := by
  let r:=fun t=>Intrinsic.R (u t).1 (u t).2
  have hRad:=GlobalOutgoing.actual_radial_equation isOpen_Ioi isPreconnected_Ioi ha hu hfree hA hV hU hC
  have hTime (t:ℝ) (ht:t∈Ici (0:ℝ)) : t∈Ioi a:=ha.trans_le ht
  have hODE (t:ℝ) (ht:t∈Ici (0:ℝ)) : HasDerivAt r (Outgoing.g (r t)) t:=
    (hRad t (hTime t ht)).1
  have hOne (t:ℝ) (ht:t∈Ici (0:ℝ)) : 1<r t:=(hRad t (hTime t ht)).2.2
  have hMono:=GlobalOutgoing.radius_strictMonoOn hODE hOne
  obtain ⟨Ta,hTa,hCross,_hCrossJet,hg,hUnique⟩:=GlobalOutgoing.section_crossing hODE hOne hRout
  have hRef:=SourceArcCenteredReference.properties (Circle.exp 0) (hu Ta (ha.trans hTa))
    (hfree Ta (ha.trans hTa))
  have hCont : ContinuousAt (fun t=>SourceSectionRadius.rate (SourceArcCenteredReference.reference (Circle.exp 0) u t)) Ta:=
    (SourceSectionRadius.continuousOn_rate.continuousAt
      (ConfigurationField.collisionFree_isOpen.mem_nhds hRef.1)).comp hRef.2.2.continuousAt
  have hRateTa : SourceSectionRadius.rate (SourceArcCenteredReference.reference (Circle.exp 0) u Ta)=Outgoing.g Rout:=by
    rw [←hCross]
    exact reference_rate _ (hu Ta (ha.trans hTa)) (hfree Ta (ha.trans hTa)) (hODE Ta hTa.le)
  have hNear : ∀ᶠt in 𝓝 Ta,Outgoing.g Rout/2<SourceSectionRadius.rate (SourceArcCenteredReference.reference (Circle.exp 0) u t):=by
    apply hCont.eventually (Ioi_mem_nhds ?_)
    change Outgoing.g Rout/2<SourceSectionRadius.rate (SourceArcCenteredReference.reference (Circle.exp 0) u Ta)
    rw [hRateTa]
    linarith only [hg]
  obtain ⟨ε,hε,hεnear⟩:=Metric.eventually_nhds_iff.mp hNear
  let b:=min (Ta/2) (min (1/2) (ε/2))
  have hb:0<b:=lt_min (half_pos hTa) (lt_min (by norm_num) (half_pos hε))
  have hbTa:b<Ta:=(min_le_left _ _).trans_lt (half_lt_self hTa)
  have hb1:b<1:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hbε:b<ε:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hLeft : r (Ta-b)<Rout:=by
    rw [←hCross]
    exact hMono (sub_nonneg.mpr hbTa.le) hTa.le (by linarith only [hb])
  have hRight : Rout<r (Ta+b):=by
    rw [←hCross]
    exact hMono hTa.le (add_nonneg hTa.le hb.le) (by linarith only [hb])
  let margin:=min ((Rout-r (Ta-b))/2) ((r (Ta+b)-Rout)/2)
  have hMargin:0<margin:=lt_min (half_pos (sub_pos.mpr hLeft)) (half_pos (sub_pos.mpr hRight))
  let m:=Outgoing.g Rout/8
  have hm:0<m:=by positivity
  refine ⟨Ta,hTa,hCross,hUnique,b,hb,hbTa,hb1,m,hm,margin,hMargin,?_⟩
  intro q
  have hRadius (t:ℝ) : SourceSectionRadius.radius (SourceArcCenteredReference.reference q u t)=r t:=
    congrFun (reference_radius q u) t
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [hRadius]
    have hh:=hMono.monotoneOn ht.1 (sub_nonneg.mpr hbTa.le) ht.2
    have hmarg:=min_le_left ((Rout-r (Ta-b))/2) ((r (Ta+b)-Rout)/2)
    dsimp only [margin] at hmarg ⊢
    linarith only [hh,hmarg]
  · rw [hRadius]
    have hmarg:=min_le_right ((Rout-r (Ta-b))/2) ((r (Ta+b)-Rout)/2)
    dsimp only [margin]
    linarith only [hmarg]
  · intro t ht
    have ht0:0≤t:=by linarith only [ht.1,hbTa]
    have hd:dist t Ta<ε:=by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).trans_lt hbε
    have hqRate:=reference_rate q (hu t (ha.trans_le ht0)) (hfree t (ha.trans_le ht0)) (hODE t ht0)
    have h0Rate:=reference_rate (Circle.exp 0) (hu t (ha.trans_le ht0)) (hfree t (ha.trans_le ht0)) (hODE t ht0)
    rw [hqRate,←h0Rate]
    have hh:=hεnear hd
    dsimp only [m]
    linarith only [hh]

private theorem compact_radius_bounds {K:Set Configuration} (hK:IsCompact K)
    (hKF:K⊆ConfigurationField.collisionFree) :
    ∃ ε>0,∃ C>0,∀ z∈K,∀ y:Configuration,‖y-z‖≤ε →
      y∈ConfigurationField.collisionFree ∧‖fderiv ℝ SourceSectionRadius.radius y‖≤C ∧
      |SourceSectionRadius.radius y-SourceSectionRadius.radius z|≤C*‖y-z‖ := by
  obtain ⟨d,hd,hInside⟩:=hK.exists_cthickening_subset_open ConfigurationField.collisionFree_isOpen hKF
  have hKC:IsCompact (Metric.cthickening d K):=hK.cthickening
  have hSmooth:ContDiffOn ℝ (⊤:ℕ∞) SourceSectionRadius.radius ConfigurationField.collisionFree:=
    fun _ hy=>(SourceSectionRadius.contDiffAt_radius hy).contDiffWithinAt
  have hD:=hSmooth.continuousOn_fderiv_of_isOpen ConfigurationField.collisionFree_isOpen (by simp)
  obtain ⟨Md,hMd⟩:=hKC.exists_bound_of_continuousOn (hD.mono hInside)
  obtain ⟨M,hM⟩:=hK.isBounded.exists_norm_le
  let ε:=min d 1
  let B:=|M|+1
  let C:=max (|Md|+1) (4*B)
  have hε:0<ε:=lt_min hd (by norm_num)
  have hC:0<C:=(by positivity : (0:ℝ) < |Md|+1).trans_le (le_max_left _ _)
  refine ⟨ε,hε,C,hC,?_⟩
  intro z hz y hy
  have hyD:y∈Metric.cthickening d K:=Metric.mem_cthickening_of_dist_le y z d K hz
    (by simpa only [dist_eq_norm] using hy.trans (min_le_left _ _))
  have hNorm:‖y‖≤B:=by
    have hh : ‖y‖≤‖y-z‖+‖z‖:=by simpa only [sub_add_cancel] using norm_add_le (y-z) z
    have he:‖y-z‖≤1:=hy.trans (min_le_right _ _)
    dsimp only [B]
    linarith only [hh,he,hM z hz,le_abs_self M]
  have hHalf (w:Configuration) (i j:Fin 4) : ‖(w i-w j)/2‖≤‖w‖:=by
    simpa only [Pi.zero_apply,sub_self,zero_div,sub_zero] using
      SourceSectionRadiusBounds.half_separation_difference_le w (0:Configuration) i j
  refine ⟨hInside hyD,(hMd y hyD).trans ?_,?_⟩
  · dsimp only [C]
    exact (le_abs_self Md).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (le_max_left _ _))
  · have hv:=SourceSectionRadiusBounds.radius_difference_le_of_axis_bounds y z
      ((hHalf y 0 1).trans hNorm) ((hHalf z 2 3).trans
        ((hM z hz).trans (by dsimp only [B];linarith only [le_abs_self M])))
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right (|Md|+1) (4*B)) (norm_nonneg _))

theorem exists_margins {a Rout:ℝ} (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree:∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout:Intrinsic.R (u 0).1 (u 0).2<Rout) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧∃ m>0,∃ margin>0,∃ ε>0,∃ Cg>0,∃ Mref>0,
    ∀q:Circle,
      (∀s∈Icc (0:ℝ) Tplus,∀t∈Icc (0:ℝ) Tplus,
        ‖SourceArcCenteredReference.reference q u t-SourceArcCenteredReference.reference q u s‖≤Mref*|t-s|) ∧
      (∀t∈Icc (0:ℝ) (Ta-b),SourceSectionRadius.radius (SourceArcCenteredReference.reference q u t)-Rout≤-2*margin) ∧
      2*margin≤SourceSectionRadius.radius (SourceArcCenteredReference.reference q u (Ta+b))-Rout ∧
      (∀t∈Icc (Ta-b) (Ta+b),∀y:Configuration,‖y-SourceArcCenteredReference.reference q u t‖≤ε →
        2*m<SourceSectionRadius.rate y) ∧
      ∀t∈Icc (0:ℝ) Tplus,∀y:Configuration,‖y-SourceArcCenteredReference.reference q u t‖≤ε →
        y∈ConfigurationField.collisionFree ∧‖fderiv ℝ SourceSectionRadius.radius y‖≤Cg ∧
        |SourceSectionRadius.radius y-SourceSectionRadius.radius (SourceArcCenteredReference.reference q u t)|≤
          Cg*‖y-SourceArcCenteredReference.reference q u t‖ := by
  obtain ⟨Ta,hTa,hCross,hUnique,b,hb,hbTa,hb1,m,hm,margin,hMargin,hBand⟩:=
    reference_band ha u hu hfree hA hV hU hC hRout
  let Tplus:=Ta+1
  have hTaTp:Ta<Tplus:=by dsimp only [Tplus];linarith
  have hRight:Ta+b<Tplus:=by dsimp only [Tplus];linarith only [hb1]
  have hLeft:0≤Ta-b:=sub_nonneg.mpr hbTa.le
  have huC:ContinuousOn u (Icc (0:ℝ) Tplus):=
    fun t ht=>(hu t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  let F:=fun p:Icc (0:ℝ) Tplus × Circle=>SourceArcCenteredReference.reference p.2 u p.1
  let K:=Set.range F
  have hFC:Continuous F:=continuous_reference huC
  have hK:IsCompact K:=isCompact_range hFC
  have hKF:K⊆ConfigurationField.collisionFree:=by
    rintro z ⟨p,rfl⟩
    exact (SourceArcCenteredReference.properties p.2 (hu p.1 (ha.trans_le p.1.property.1))
      (hfree p.1 (ha.trans_le p.1.property.1))).1
  have hMean:Continuous SourceRigidResidual.mean:=by
    unfold SourceRigidResidual.mean EulerLean.Vortex.centroid
    fun_prop
  have hField:=field_contDiffOn.continuousOn
  have hCentered:ContinuousOn SourceArcFieldLipschitz.centeredField ConfigurationField.collisionFree:=
    continuousOn_pi.mpr (fun i=>((continuous_apply i).comp_continuousOn hField).sub
      (hMean.comp_continuousOn hField))
  obtain ⟨MF,hMF⟩:=hK.exists_bound_of_continuousOn (hCentered.mono hKF)
  let Mref:=|MF|+1
  have hMref:0<Mref:=by positivity
  have hRefJet (q:Circle) (t:ℝ) (ht:t∈Icc (0:ℝ) Tplus):=
    (SourceArcCenteredReference.properties q (hu t (ha.trans_le ht.1)) (hfree t (ha.trans_le ht.1))).2.2
  have hRefBound (q:Circle) (t:ℝ) (ht:t∈Icc (0:ℝ) Tplus) :
      ‖deriv (SourceArcCenteredReference.reference q u) t‖≤Mref:=by
    rw [(hRefJet q t ht).deriv]
    exact (hMF _ ⟨(⟨t,ht⟩,q),rfl⟩).trans (by dsimp only [Mref];linarith only [le_abs_self MF])
  have hRefLip (q:Circle) (s:ℝ) (hs:s∈Icc (0:ℝ) Tplus) (t:ℝ) (ht:t∈Icc (0:ℝ) Tplus) :
      ‖SourceArcCenteredReference.reference q u t-SourceArcCenteredReference.reference q u s‖≤Mref*|t-s|:=by
    simpa only [Real.norm_eq_abs] using (convex_Icc (0:ℝ) Tplus).norm_image_sub_le_of_norm_deriv_le
      (fun z hz=>(hRefJet q z hz).differentiableAt) (hRefBound q) hs ht
  obtain ⟨ε0,hε0,Cg,hCg,hBounds⟩:=compact_radius_bounds hK hKF
  have hBandSub:Icc (Ta-b) (Ta+b)⊆Icc (0:ℝ) Tplus:=Icc_subset_Icc hLeft hRight.le
  let Fb:=fun p:Icc (Ta-b) (Ta+b) × Circle=>SourceArcCenteredReference.reference p.2 u p.1
  let Kb:=Set.range Fb
  have hKb:IsCompact Kb:=isCompact_range (continuous_reference (huC.mono hBandSub))
  let O:=ConfigurationField.collisionFree∩SourceSectionRadius.rate⁻¹' Ioi (2*m)
  have hO:IsOpen O:=SourceSectionRadius.continuousOn_rate.isOpen_inter_preimage
    ConfigurationField.collisionFree_isOpen isOpen_Ioi
  have hKbO:Kb⊆O:=by
    rintro z ⟨p,rfl⟩
    refine ⟨?_,?_⟩
    · exact hKF ⟨(⟨p.1.1,hBandSub p.1.property⟩,p.2),rfl⟩
    · have hh:=(hBand p.2).2.2 p.1 p.1.property
      change 2*m<SourceSectionRadius.rate (SourceArcCenteredReference.reference p.2 u p.1)
      linarith only [hh,hm]
  obtain ⟨εb,hεb,hBandInside⟩:=hKb.exists_cthickening_subset_open hO hKbO
  let ε:=min ε0 εb
  refine ⟨Ta,hTa,hCross,hUnique,Tplus,hTaTp,b,hb,hbTa,hRight,m,hm,margin,hMargin,
    ε,lt_min hε0 hεb,Cg,hCg,Mref,hMref,?_⟩
  intro q
  refine ⟨hRefLip q,(hBand q).1,(hBand q).2.1,?_,?_⟩
  · intro t ht y hy
    apply (hBandInside (Metric.mem_cthickening_of_dist_le y
      (SourceArcCenteredReference.reference q u t) εb Kb ⟨(⟨t,ht⟩,q),rfl⟩
      (by simpa only [dist_eq_norm] using hy.trans (min_le_right _ _)))).2
  · intro t ht y hy
    exact hBounds _ ⟨(⟨t,ht⟩,q),rfl⟩ y (hy.trans (min_le_left _ _))

end EulerLean.Vortex.SourceArcSectionMargins
