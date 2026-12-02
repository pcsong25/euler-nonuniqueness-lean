import EulerLean.Patch.HierarchyCentroidReferenceDriftC1
import EulerLean.Patch.SourceMeanCenter
import EulerLean.Patch.TransportedCanonicalReference

/-!
# Actual adjacent unsigned-mean displacement from physical time zero

Source printed56. ONE original canonical history supplies both adjacent
means and their true quarter-average velocity jets. The SAME reference
velocity cancels before taking norms. Actual AC and the original planar
FTC retain the physical-zero mean difference, without resetting a stage.
No prescribed speed, mean equation, phase or future geometry is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAdjacentMeanDisplacementC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem bound {H T q L δ cGap : ℝ} (hT : 0<T) (hTH : T≤H)
    (hq : 3≤q) (hL : Real.log 8≤L)
    (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hc : 0<cGap)
    (hMargin : Scales.h L/4≤δ) {n N : ℕ} (hnN : n+1≤N)
    (ε : Fin 4→ℝ) (hε : ∀i,|ε i|=1)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H
      (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn H Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀j≤N,∀i,Flow.ExactTransportOn H (μ j i) (μ₀ j i) X)
    (hInit : Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop : ∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos : ∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)
    (hmass : ∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)
    (hCS : ∀j≤N,∀i,HasCompactSupport (μ₀ j i))
    (hμ : ∀j≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (hcarrier : ∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference H Ω t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ j i t y=0)
    (σ : ℝ→ℕ→ℝ)
    (hσ : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),cGap≤σ t k ∧ σ t k≤1)
    (hsep : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i:Fin 4,∀j∈Finset.univ.erase i,
      σ t k*Scales.d q L k≤‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hCore : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ k i) t) (σ t k*Scales.d q L k/32)→μ k i t y=0) :
    let u:=fun t=>canonicalVelocity (Ω t)
    let Z:=TransportedCanonicalReference.reference H Ω
    let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
    let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t
    let Kspeed:=256/cGap^2+8/cGap
    let v:=Scales.Gamma q L n/Scales.d q L n
    let Cline:=2*Kspeed+272
    let g:=fun t=>c n t-c (n+1) t
    let gr:=fun t=>r n t-r (n+1) t
    (∀t∈Icc (0:ℝ) T,∀j≤N,∀i,
      MemLp (μ j i t) 1 volume ∧ MemLp (μ j i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ j i t y) ∧ (∫y:Plane,μ j i t y)=1 ∧
      Integrable (fun y:Plane=>μ j i t y • y) volume ∧
      centroid (μ j i) t∈Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) ∧
      Integrable (fun y:Plane=>μ j i t y • u t y) volume) ∧
    (∀k∈Icc n (n+1),AbsolutelyContinuousOnInterval (c k) 0 T ∧
      ContinuousOn (r k) (Icc 0 T) ∧ Integrable (r k) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      ∀t∈Ioo (0:ℝ) T,HasDerivAt (c k) (r k t) t ∧
        ‖r k t-u t (Z t)‖≤136*Scales.h L^Scales.beta q*Scales.R L k+
          Kspeed*(Scales.Gamma q L k/Scales.d q L k)) ∧
    AbsolutelyContinuousOnInterval g 0 T ∧ ContinuousOn gr (Icc 0 T) ∧
    Integrable gr ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∀t∈Ioo (0:ℝ) T,HasDerivAt g (gr t) t ∧
      ‖gr t‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)) ∧
    (∀t∈Icc (0:ℝ) T,g t=g 0+∫s in 0..t,gr s) ∧
    ∀t∈Icc (0:ℝ) T,‖g t-g 0‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*t :=by
  dsimp only
  classical
  let u:=fun t=>canonicalVelocity (Ω t)
  let Z:=TransportedCanonicalReference.reference H Ω
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t
  let Kspeed:=256/cGap^2+8/cGap
  let v:=Scales.Gamma q L n/Scales.d q L n
  let Cline:=2*Kspeed+272
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>r n t-r (n+1) t
  have hH:0<H:=hT.trans_le hTH
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hTH⟩
  have hReg (j:ℕ) (hj:j≤N) (i:Fin 4):=
    CanonicalCentroidC1.centroid_c1 hH hflow hΩtr hΩ1 hΩTop (htr j hj i)
      (memLp_one_iff_integrable.mp (h1 j hj i)) (hCS j hj i) (hμ j hj i)
  have hMoment (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):
      MemLp (μ j i t) 1 volume ∧ MemLp (μ j i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ j i t y) ∧ (∫y:Plane,μ j i t y)=1 ∧
      Integrable (fun y:Plane=>μ j i t y • y) volume ∧
      centroid (μ j i) t∈Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) ∧
      Integrable (fun y:Plane=>μ j i t y • u t y) volume:=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport
      (hflow.inverse_at t (hTime t ht)) (htr j hj i t (hTime t ht))
      (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
    have hm:(∫y:Plane,μ j i t y)=1:=hp.2.2.trans (hmass j hj i)
    have ht1:MemLp (μ j i t) 1 volume:=memLp_one_iff_integrable.mpr hp.1
    have htTop:MemLp (μ j i t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t (hTime t ht)).1
    have hb:=SourceProbabilityCentroidBall.centroid_mem_closedBall ht1 htTop hp.2.1 hm
      (mul_nonneg hδ (Scales.R_pos L j).le) (hcarrier t ht j hj i)
    exact ⟨ht1,htTop,hp.2.1,hm,hb.1,hb.2.2,(hReg j hj i).2.2.1 t (hTime t ht)⟩
  have hSub:uIcc (0:ℝ) T⊆uIcc 0 H:=by
    simpa only [uIcc_of_le hT.le,uIcc_of_le hH.le] using Icc_subset_Icc le_rfl hTH
  have hMean (k:ℕ) (hk:k∈Icc n (n+1)):
      AbsolutelyContinuousOnInterval (c k) 0 T ∧ ContinuousOn (r k) (Icc 0 T) ∧
      Integrable (r k) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      ∀t∈Ioo (0:ℝ) T,HasDerivAt (c k) (r k t) t ∧
        ‖r k t-u t (Z t)‖≤136*Scales.h L^Scales.beta q*Scales.R L k+
          Kspeed*(Scales.Gamma q L k/Scales.d q L k):=by
    have hkN:k≤N:=hk.2.trans hnN
    have hAC:AbsolutelyContinuousOnInterval (c k) 0 T:=
      (SourceMeanCenter.absolutelyContinuous_mean (fun i=>(hReg k hkN i).2.1)).mono hSub
    have hRC:ContinuousOn (r k) (Icc 0 T):=by
      change ContinuousOn (fun t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t) (Icc 0 T)
      exact (continuousOn_finsetSum _ (fun i _=>(hReg k hkN i).1.mono
        (Icc_subset_Icc le_rfl hTH))).const_smul (4:ℝ)⁻¹
    have hRI:Integrable (r k) ((volume:Measure ℝ).restrict (Icc 0 T)):=
      hRC.integrableOn_compact isCompact_Icc
    refine ⟨hAC,hRC,hRI,?_⟩
    intro t ht
    have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
    have htH:t∈Ioo (0:ℝ) H:=⟨ht.1,ht.2.trans_le hTH⟩
    have hJet:HasDerivAt (c k) (r k t) t:=by
      simpa only [c,r,u,centroidRate,Fintype.card_fin,Nat.cast_ofNat] using
        SourceMeanCenter.hasDerivAt_mean (fun i=>(hReg k hkN i).2.2.2.1 t htH)
    have hBound (i:Fin 4):‖centroidRate (μ k i) u t-u t (Z t)‖≤
        136*Scales.h L^Scales.beta q*Scales.R L k+
          Kspeed*(Scales.Gamma q L k/Scales.d q L k):=by
      have hs:=hσ t htC k hk
      have hspos:0<σ t k:=hc.trans_le hs.1
      have hm:Scales.h L*σ t k/4≤δ:=
        (div_le_div_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 (Scales.h_pos L).le)
          (by norm_num)).trans hMargin
      have hp:=HierarchyCentroidReferenceDriftC1.at_time hH hq hL hScale hδ hδmax
        hspos hs.2 hm hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
        (hCS k hkN i) (hμ k hkN i) t htH (Z t) (hcarrier t htC)
        (hsep t htC k hk i) (hCore t htC k hk)
      have hK:256/(σ t k)^2+8/(σ t k)≤Kspeed:=by
        exact add_le_add
          (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
            (pow_le_pow_left₀ hc.le hs.1 2))
          (div_le_div_of_nonneg_left (by norm_num) hc hs.1)
      have hh:=hp.2.2.2.2.2.2.2.2.2
      rw [(hReg k hkN i).2.2.2.1 t htH |>.deriv] at hh
      exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK
        (div_nonneg (Scales.Gamma_pos q L k).le (Scales.d_pos q L k).le)))
    refine ⟨hJet,?_⟩
    have hConst:(4:ℝ)⁻¹ • (∑i:Fin 4,u t (Z t))=u t (Z t):=by
      simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    have he:r k t-u t (Z t)=(4:ℝ)⁻¹ • ∑i:Fin 4,(centroidRate (μ k i) u t-u t (Z t)):=by
      rw [Finset.sum_sub_distrib,smul_sub,hConst]
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤(4:ℝ)⁻¹)]
    exact ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hBound i)) (by norm_num))).trans_eq
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)
  have hn:n∈Icc n (n+1):=⟨le_rfl,Nat.le_succ n⟩
  have hn1:n+1∈Icc n (n+1):=⟨Nat.le_succ n,le_rfl⟩
  have hRad:Scales.R L (n+1)≤Scales.R L n:=
    StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le (Nat.le_succ n)
  have hd:Scales.d q L (n+1)≤Scales.d q L n:=by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Scales.R_pos L (n+1)).le hRad (Scales.rho_pos hq).le) (Scales.h_pos L).le
  have hv:Scales.Gamma q L (n+1)/Scales.d q L (n+1)≤v:=by
    change (Scales.d q L (n+1))^Scales.beta q/Scales.d q L (n+1)≤
      (Scales.d q L n)^Scales.beta q/Scales.d q L n
    rw [←Real.rpow_sub_one (Scales.d_pos q L (n+1)).ne',←Real.rpow_sub_one (Scales.d_pos q L n).ne']
    exact Real.rpow_le_rpow (Scales.d_pos q L (n+1)).le hd (sub_nonneg.mpr (Scales.one_lt_beta hq).le)
  have hgAC:AbsolutelyContinuousOnInterval g 0 T:=(hMean n hn).1.sub (hMean (n+1) hn1).1
  have hgC:ContinuousOn gr (Icc (0:ℝ) T):=(hMean n hn).2.1.sub (hMean (n+1) hn1).2.1
  have hgI:Integrable gr ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (hMean n hn).2.2.1.sub (hMean (n+1) hn1).2.2.1
  have hgJet (t:ℝ) (ht:t∈Ioo (0:ℝ) T):HasDerivAt g (gr t) t:=
    ((hMean n hn).2.2.2 t ht).1.sub ((hMean (n+1) hn1).2.2.2 t ht).1
  have hgBound (t:ℝ) (ht:t∈Ioo (0:ℝ) T):
      ‖gr t‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n):=by
    have h0:=((hMean n hn).2.2.2 t ht).2
    have h1:=((hMean (n+1) hn1).2.2.2 t ht).2
    have hK:0≤Kspeed:=by dsimp only [Kspeed];positivity
    have hβ:0≤Scales.h L^Scales.beta q:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    have h1':‖r (n+1) t-u t (Z t)‖≤136*Scales.h L^Scales.beta q*Scales.R L n+Kspeed*v:=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_left hRad (by positivity))
        (mul_le_mul_of_nonneg_left hv hK))
    have he:gr t=(r n t-u t (Z t))-(r (n+1) t-u t (Z t)):=by
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [he]
    apply (norm_sub_le _ _).trans ((add_le_add h0 h1').trans ?_)
    have hv0:0≤v:=div_nonneg (Scales.Gamma_pos q L n).le (Scales.d_pos q L n).le
    have hR0:0≤Scales.h L^Scales.beta q*Scales.R L n:=mul_nonneg hβ (Scales.R_pos L n).le
    dsimp only [Cline]
    nlinarith only [hv0,hR0,hK]
  have hgAE:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt g (gr t) t:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hgJet t ht)
  have hFTC:=PlanarACIntegralEquation.eq_integral hT.le hgAC hgI hgAE
  refine ⟨hMoment,hMean,hgAC,hgC,hgI,fun t ht=>⟨hgJet t ht,hgBound t ht⟩,hFTC,?_⟩
  intro t ht
  have hInt:‖∫s in 0..t,gr s‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*t:=by
    have hb:∀ᵐs∂(volume:Measure ℝ),s∈uIoc (0:ℝ) t→
        ‖gr s‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n):=by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton T : (volume:Measure ℝ) {T}=0)] with s hs hst
      have hs':s≠T:=by simpa only [mem_compl_iff,mem_singleton_iff] using hs
      rw [uIoc_of_le ht.1] at hst
      exact hgBound s ⟨hst.1,lt_of_le_of_ne (hst.2.trans ht.2) hs'⟩
    simpa only [sub_zero,abs_of_nonneg ht.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  change ‖g t-g 0‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*t
  rw [hFTC t ht,add_sub_cancel_left]
  exact hInt

end EulerLean.Patch.HierarchyAdjacentMeanDisplacementC1
