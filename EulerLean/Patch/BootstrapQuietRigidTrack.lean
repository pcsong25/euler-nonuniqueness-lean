import EulerLean.Patch.BootstrapQuietPrimitiveDrift
import EulerLean.Patch.BootstrapQuietOffsetGrowth
import EulerLean.Patch.QuietReceiverRigidChart

/-! Over the actual receiver event the rigid comparison starts from the selected quiet phase
at donor exit. The incoming elapsed time remains in the bound. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuietRigidTrack
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1
open private distance_to_reference from EulerLean.Patch.QuietReceiverRigidChart
open private numerical_bounds from EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1

theorem eventually_track {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∃Rquiet>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {B:BootstrapRegimeComparison.Constants},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N → 0≤te → 0<S →
      let τ:=tau q L n
      let T:=time te τ S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T → ∀Φ:Phases n,PhaseData h n Φ T →
      let p:=fun b s=>actualParameters q L (canonicalTags h b) n (Φ (Fin.last n) b) (time te τ s)
      ∀s∈Icc (0:ℝ) S,‖p 1 s-ReferenceChartUpperGradientProjection.reference (Φ (Fin.last n) 0 te) s‖≤
        ‖p 1 s-p 0 s‖+Rquiet*ReferenceBox.width q L n*(1+te/τ+s)^2 := by
  obtain ⟨D,hD,hdrift⟩:=BootstrapQuietPrimitiveDrift.eventually_drift h3 hr hu hδ
  let a:=2*C.CA
  let b:=2*C.CV
  let u:=C.BRef
  let e:=BootstrapQuietOffsetGrowth.coefficient
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hV,hA,_,_,hU,_⟩:=hr.1
  have ha0:0<a:=by dsimp only [a];positivity
  have hb0:0<b:=by dsimp only [b];positivity
  have hu0:0<u:=hU
  have he0:0<e:=BootstrapQuietOffsetGrowth.coefficient_pos
  refine ⟨a+b+u+2*D+e,by positivity,?_⟩
  filter_upwards [hdrift,eventually_scale_admissible h3,eventually_ge_atTop (Real.log e/(beta q+2))] with L hdr hl hnum
  intro N n hq h H te S B hg hzero hn hte hS
  dsimp only
  intro hend hc Φ hΦ s hs
  let τ:=tau q L n
  let t:=time te τ s
  let T:=time te τ S
  let w:=ReferenceBox.width q L n
  let v:=te/τ+s
  let φ:=Φ (Fin.last n) 0
  let p:=fun mode=>actualParameters q L (canonicalTags h mode) n (Φ (Fin.last n) mode) t
  have hτ:0<τ:=tau_pos q L n
  have hT:0<T:=add_pos_of_nonneg_of_pos hte (mul_pos hτ hS)
  have ht:t∈Icc (0:ℝ) T:=⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hteT:te∈Icc (0:ℝ) T:=⟨hte,le_add_of_nonneg_right (mul_nonneg hτ.le hS.le)⟩
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (hend.trans hg.2.2.choose_spec.2.1.1.2)⟩
  have hv0:0≤v:=add_nonneg (div_nonneg hte hτ.le) hs.1
  have hv:t/τ=v:=by dsimp only [t,time,v];field_simp [hτ.ne']
  have hq0:0≤τ*Scales.h L^beta q:=mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hqw:τ*Scales.h L^beta q≤w:=le_add_of_nonneg_right (sq_nonneg _)
  have hw:0≤w:=hq0.trans hqw
  have quad1:1≤(1+v)^2:=by nlinarith only [hv0,sq_nonneg v]
  have quadv:v≤(1+v)^2:=by nlinarith only [hv0,sq_nonneg v]
  have hrow (mode:Fin 2):=(hg.2.2.choose_spec.2.1.2.2 mode n hn.le t ⟨ht.1,ht.2.trans hend⟩).2.2.2.2.1
    (BootstrapCoarserCharts.charts_on_prefix hc le_rfl ht.2 mode)
  have hp (mode:Fin 2):p mode=actualParameters q L (tags h mode) n (Φ (Fin.last n) mode) t:=
    BootstrapCoarserParameterFlow.parameters_eq h h3 ht1 mode n _
  have hAction:|(p 1).1.1-1|≤a*w*v:=by
    rw [hp 1]
    apply (hrow 1).2.2.1.trans_eq
    rw [←hv];dsimp only [a,w,ReferenceBox.width,τ];field_simp [(tau_pos q L n).ne']
  have hStable:|(p 1).1.2.2|≤b*w:=by
    rw [hp 1]
    change |ActualSaddle.V (axes q L n (tags h 1) t).1.1 (axes q L n (tags h 1) t).1.2|≤_
    rw [←(hrow 1).1.2.2.1]
    exact (hrow 1).2.1
  have hUnstable:|(p 0).1.2.1|≤u*w:=by
    rw [hp 0]
    change |ActualSaddle.U (axes q L n (tags h 0) t).1.1 (axes q L n (tags h 0) t).1.2|≤_
    rw [←(hrow 0).1.2.1]
    exact (hrow 0).2.2.2.2.1 rfl
  have hOffset:‖(p 0).2.2‖≤e*w*v:=by
    let ρ:=positionRatio q L n
    have hρ:ρ≤1:=(positionRatio_le_one_eighth h3 hl.1 n).trans (by norm_num)
    have hB:=numerical_bounds h3 (L_pos_of_log_eight_le hl.1).le he0 hnum n t ht1
    have hxi:=BootstrapQuietOffsetGrowth.on_chart_of_zero hg hzero hu hδ ha hk hl.1 hl.2 hn.le ⟨ht.1,ht.2.trans hend⟩
    change ‖(p 0).2.2‖≤ρ*(e*ρ^2)*(t/τ) at hxi
    rw [hv] at hxi
    exact hxi.trans (mul_le_mul_of_nonneg_right (((mul_le_of_le_one_left hB.1 hρ).trans hB.2.1).trans
      (mul_le_mul_of_nonneg_left hqw he0.le)) hv0)
  have drift:=hdr hg hn.le hT hend Φ hΦ
  have hsDrift:=drift t ht
  have heDrift:=drift te hteT
  change |φ t+t/τ-φ 0|≤D*w*(1+t/τ)^2 at hsDrift
  change |φ te+te/τ-φ 0|≤D*w*(1+te/τ)^2 at heDrift
  rw [hv] at hsDrift
  have hv2:(1+te/τ)^2≤(1+v)^2:=pow_le_pow_left₀ (by positivity) (by dsimp only [v];linarith only [hs.1]) 2
  have hφ:|(p 0).2.1-(φ te-s)|≤(2*D)*w*(1+v)^2:=by
    change |φ t-(φ te-s)|≤_
    have he:=heDrift.trans (mul_le_mul_of_nonneg_left hv2 (mul_nonneg hD.le hw))
    rw [abs_le] at hsDrift he ⊢
    dsimp only [v] at hsDrift he ⊢
    constructor <;> linarith only [hsDrift.1,hsDrift.2,he.1,he.2]
  have hsum:=distance_to_reference (p 1) (p 0) (φ te) s
  have hAA:=hAction.trans (mul_le_mul_of_nonneg_left quadv (mul_nonneg ha0.le hw))
  have hVV:=hStable.trans (le_mul_of_one_le_right (mul_nonneg hb0.le hw) quad1)
  have hUU:=hUnstable.trans (le_mul_of_one_le_right (mul_nonneg hu0.le hw) quad1)
  have hXX:=hOffset.trans (mul_le_mul_of_nonneg_left quadv (mul_nonneg he0.le hw))
  rw [add_assoc 1 (te/tau q L n) s]
  change ‖p 1-ReferenceChartUpperGradientProjection.reference (φ te) s‖≤‖p 1-p 0‖+(a+b+u+2*D+e)*w*(1+v)^2
  nlinarith only [hsum,hAA,hVV,hUU,hφ,hXX]

end EulerLean.Patch.BootstrapQuietRigidTrack
