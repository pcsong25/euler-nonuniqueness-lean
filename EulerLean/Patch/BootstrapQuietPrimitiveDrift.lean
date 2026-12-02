import EulerLean.Patch.BootstrapPrimitivePayment
import EulerLean.Patch.BootstrapRetainedParameters
import EulerLean.Patch.OriginalMeasuredDirection

/-! Physical quiet rotation in the retained chart. The primitive fixes the real branch
throughout the original history and bounds its drift at every time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapQuietPrimitiveDrift
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open BootstrapPrimitiveChartHistory BootstrapPrimitivePayment
open private same_angle from EulerLean.Patch.BootstrapRetainedParameters
open private primitive_bound from EulerLean.Patch.OriginalMeasuredDirection

private def coefficient (C:BootstrapRegimeGeometry.Constants) : ℝ :=
  |2*C.CV|+|2*C.CA|+|(2*C.Cχ)^2|+1+|4*(2*C.Crot)*(8192+256)|

private theorem majorant_bound {q L t:ℝ} (h3:3≤q) (hL:0≤L) (ht:0≤t) (C:BootstrapRegimeGeometry.Constants) (n:ℕ) :
    majorant q L t C n≤coefficient C*ReferenceBox.width q L n*(1+t/tau q L n) := by
  let τ:=tau q L n
  let h₀:=Scales.h L
  let Rn:=R L n
  let w:=ReferenceBox.width q L n
  let x:=t/τ
  have hτ:0<τ:=tau_pos q L n
  have hx:0≤x:=div_nonneg ht hτ.le
  have hb:=beta_pos h3
  have hh:h₀≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  have hR:Rn≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sq_nonneg _))
  have hRpow:Rn^(9*alpha q)≤1:=Real.rpow_le_one (R_pos L n).le hR (by positivity [alpha_pos h3])
  have hhs:h₀^(3*beta q)≤h₀^beta q:=Real.rpow_le_rpow_of_exponent_ge (h_pos L) hh (by linarith only [hb])
  have hg0:0≤τ*h₀^beta q:=mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hgw:τ*h₀^beta q≤w:=le_add_of_nonneg_right (sq_nonneg _)
  have hw:0≤w:=hg0.trans hgw
  have hew:(eta q L n)^2≤w:=le_add_of_nonneg_left hg0
  have hχ:(h₀^(3*beta q)*Rn^(9*alpha q))*τ≤w:=by
    exact ((mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.rpow_nonneg (h_pos L).le _) hRpow).trans hhs) hτ.le).trans_eq (mul_comm _ _)).trans hgw
  let a:=|2*C.CV|
  let b:=|2*C.CA|
  let c:=|(2*C.Cχ)^2|
  let d:=4*(2*C.Crot)*(8192+256)
  have first:(a+b*x)*w≤(a+b)*w*(1+x):=by nlinarith only [mul_nonneg (mul_nonneg (show 0≤a from abs_nonneg _) hw) hx,mul_nonneg (show 0≤b from abs_nonneg _) hw]
  have second:(c*h₀^(3*beta q)*Rn^(9*alpha q)+h₀^beta q)*τ≤(c+1)*w:=by
    nlinarith only [mul_le_mul_of_nonneg_left hχ (show 0≤c from abs_nonneg _),hgw]
  have third:d*(eta q L n)^2≤|d| *w:=mul_le_mul (le_abs_self _) hew (sq_nonneg _) (abs_nonneg _)
  change (a+b*x)*w+(c*h₀^(3*beta q)*Rn^(9*alpha q)+h₀^beta q)*τ+d*(eta q L n)^2≤(a+b+c+1+|d|)*w*(1+x)
  nlinarith only [first,second,third,mul_nonneg (mul_nonneg (show 0≤c from abs_nonneg _) hw) hx,mul_nonneg hw hx,mul_nonneg (mul_nonneg (abs_nonneg d) hw) hx]

set_option maxHeartbeats 500000 in
theorem eventually_drift {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) :
    ∃D>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H T:ℝ} {B:BootstrapRegimeComparison.Constants},
      Regime C B r h H → n≤N → 0<T → T≤H → ∀Φ:Phases n,PhaseData h n Φ T →
      ∀t∈Icc (0:ℝ) T,let φ:=Φ (Fin.last n) 0
        |φ t+t/tau q L n-φ 0|≤D*ReferenceBox.width q L n*(1+t/tau q L n)^2 := by
  obtain ⟨A,hA,hprimitive⟩:=on_chart h3 hr hu hδ
  obtain ⟨K,hK,_,hab⟩:=primitive_bound
  have hB0:0<C.BRef:=hr.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let G:=coefficient C
  have hG:0<G:=by dsimp only [G,coefficient];positivity
  refine ⟨A*G+2*K*C.BRef,by positivity,?_⟩
  filter_upwards [hprimitive,eventually_gt_atTop (0:ℝ)] with L path hl
  intro N n hq h H T B hg hn hT hTH Φ hΦ
  let τ:=tau q L n
  let w:=ReferenceBox.width q L n
  let Y:=T/τ
  let φ:=Φ (Fin.last n) 0
  let γ:=axesPath h 0 n
  let U:=unstablePath h 0 n
  have hτ:0<τ:=tau_pos q L n
  have hw:0≤w:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hY:0<Y:=div_pos hT hτ
  have hT1:=hTH.trans hg.2.2.choose_spec.2.1.1.2
  have htime {x:ℝ} (hx:x∈Icc (0:ℝ) Y):time 0 τ x∈Icc (0:ℝ) T:=by
    exact ⟨by simpa only [time,zero_add] using mul_nonneg hτ.le hx.1,
      by simpa only [time,zero_add,mul_comm] using (le_div_iff₀ hτ).mp hx.2⟩
  have quiet (t:ℝ) (ht:t∈Icc (0:ℝ) T):= (hg.2.2.choose_spec.2.1.2.2 0 n hn t ⟨ht.1,ht.2.trans hTH⟩).2.2.2.2.1 (Or.inl rfl)
  have hγ (x:ℝ) (hx:x∈Icc (0:ℝ) Y) : γ x=axes q L n (tags h 0) (time 0 τ x):=
    BootstrapChartMaterial.canonical_axes h h3 0 n ⟨(htime hx).1,(htime hx).2.trans hT1⟩
  obtain ⟨θ,hθ⟩:=path hg hT hTH hn 0 (fun _ _=>Or.inl rfl)
  have hRet:EqOn θ (fun x=>φ (time 0 τ x)) (Icc (0:ℝ) Y):=by
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hθ.2.1
      ((hΦ (Fin.last n) 0).1.comp (show ContinuousOn (time 0 τ) (Icc (0:ℝ) Y) by unfold time;fun_prop)
        (fun _ hx=>htime hx)) ?_ (a:=0) ⟨le_rfl,hY.le⟩ ?_
    · intro x hx
      let t:=time 0 τ x
      let b:=axes q L n (tags h 0) t
      have hP:0<Intrinsic.A b.1.1 b.1.2:=by linarith only [(abs_le.mp (quiet t (htime hx)).1.2.2.2.2.2.1).1,hδ]
      change Circle.exp (θ x)=Circle.exp (φ t)
      have h₁:=congrArg Prod.fst (hθ.2.2.2.1 x hx)
      change (γ x).1=Reconstruction.fromSaddle (Intrinsic.A (γ x).1.1 (γ x).1.2) (ActualSaddle.U (γ x).1.1 (γ x).1.2) (ActualSaddle.V (γ x).1.1 (γ x).1.2) (θ x) at h₁
      rw [hγ x hx] at h₁
      have h₂:=congrArg Prod.fst ((hΦ (Fin.last n) 0).2.2 t (htime hx))
      change b.1=Reconstruction.fromSaddle (Intrinsic.A b.1.1 b.1.2) (ActualSaddle.U b.1.1 b.1.2) (ActualSaddle.V b.1.1 b.1.2) (φ t) at h₂
      exact same_angle hP (h₁.symm.trans h₂)
    · have hinit:=hθ.2.2.1
      have hat:=hγ 0 ⟨le_rfl,hY.le⟩
      simp only [time,mul_zero,add_zero] at hat ⊢
      change θ 0=Complex.arg (γ 0).1.1-SourceCommonPhasePaths.relativePhase (γ 0).1/2 at hinit
      rw [hat] at hinit
      exact hinit.trans (hΦ (Fin.last n) 0).2.1.symm
  have hP (x:ℝ) (hx:x∈Icc (0:ℝ) Y):|PhasePrimitive.P (U x)|≤K*C.BRef*w:=by
    let t:=time 0 τ x
    have hrow:=quiet t (htime hx)
    have hud:U x=unstable q L n (tags h 0) t:=by
      change ActualSaddle.U (γ x).1.1 (γ x).1.2=_
      rw [hγ x hx];exact hrow.1.2.1.symm
    have hmn:|U x|≤1/16:=by rw [hud,hrow.1.2.1];exact hrow.1.2.2.2.1.trans hu
    have hwb:|U x|≤C.BRef*w:=hud ▸ hrow.2.2.2.2.1 rfl
    exact (hab _ (by simpa only [mem_Icc,neg_div] using abs_le.mp hmn)).trans ((mul_le_mul_of_nonneg_left hwb hK.le).trans_eq (mul_assoc _ _ _).symm)
  intro t ht
  let x:=t/τ
  have hx:x∈Icc (0:ℝ) Y:=⟨div_nonneg ht.1 hτ.le,div_le_div_of_nonneg_right ht.2 hτ.le⟩
  have hsi:IntervalIntegrable (price h 0 C n) volume 0 x:=hθ.2.2.2.2.2.2.2.1.mono_set (by
    rw [uIcc_of_le hx.1,uIcc_of_le hY.le];exact Icc_subset_Icc_right hx.2)
  have hM:=majorant_bound h3 hl.le ht.1 C n
  have hint: (∫v in 0..x,price h 0 C n v)≤x*(G*w*(1+x)):=by
    have hi:=intervalIntegral.integral_mono_on hx.1 hsi (intervalIntegrable_const (c:=majorant q L t C n))
      (fun v hv=>pointwise hg (ht.2.trans hTH) hn 0 (fun _ _=>Or.inl rfl) hv)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hM hx.1)
  have hd:=((hθ.2.2.2.2.2.2.2.2.2 x hx).2).trans (mul_le_mul_of_nonneg_left hint hA.le)
  have hpx:=hP x hx
  have hp0:=hP 0 ⟨le_rfl,hY.le⟩
  have h0:=hRet (show (0:ℝ)∈Icc 0 Y from ⟨le_rfl,hY.le⟩)
  have hxret:=hRet hx
  have htx:time 0 τ x=t:=by simp only [time,zero_add,x,mul_div_cancel₀ _ hτ.ne']
  change θ x=φ (time 0 τ x) at hxret
  rw [htx] at hxret
  change |(θ x+x-PhasePrimitive.P (U x))-(θ 0+0-PhasePrimitive.P (U 0))|≤_ at hd
  change θ 0=φ (time 0 τ 0) at h0
  simp only [time,mul_zero,add_zero] at h0
  rw [hxret,h0,add_zero] at hd
  change |φ t+x-φ 0|≤(A*G+2*K*C.BRef)*w*(1+x)^2
  rw [abs_le] at hd hpx hp0 ⊢
  have hcoef:0≤K*C.BRef*w:=by positivity
  have hfirst:0≤A*G*w:=by positivity
  constructor <;> nlinarith only [hd.1,hd.2,hpx.1,hpx.2,hp0.1,hp0.2,hfirst,mul_nonneg hfirst hx.1,
    mul_nonneg hcoef hx.1,mul_nonneg hcoef (sq_nonneg x)]

end EulerLean.Patch.BootstrapQuietPrimitiveDrift
