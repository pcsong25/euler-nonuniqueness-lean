import EulerLean.Vortex.IntervalAngleLift
import EulerLean.Patch.CompactLabelScalarMaximum
import EulerLean.Patch.TransportMoment
import EulerLean.Foundation.LocalACScalarComposition
import EulerLean.Vortex.Reconstruction

/-!
# One actual common phase for two labeled AC axes

Source PDF pp.12,46--47: z has phase theta+phi/2 and w has phase theta-phi/2.
The literal relative phase is arg(z*conj(w)); positive C=2*Im(z*conj(w))
keeps it on the genuine smooth upper-half-plane branch. The original axes
are AC on the whole closed interval and C1 only in its interior.

One anchored interval lift of z is constructed, then its actual angular
rate is proved L1 from the original AC derivative and continuous nonzero
inverse BEFORE the true closed FTC/integral-primitive proof gives lift AC.
Local C1 scalar composition gives relative-phase AC. Their difference
therefore gives one common real phase, with exact initial value, BOTH
closed labeled polar reconstructions, interior C1 and the actual averaged
angular jet. No prescribed rigid frequency is substituted for that jet.

Only ordinary axis regularity, true positive-C geometry and one initial
polar equality are inputs. Actual transported-centroid producers can supply
these curve data. No desired phase, derivative, integrability, future chart,
Euler field, clock, orbit, physical rotation or phase retuning is assumed.
This per-curve theorem asserts no joint parameter lift or relative estimate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceCommonPhasePaths
open Set Filter MeasureTheory Vortex
open scoped Topology
open Vortex.Reconstruction

def relativePhase (p : Plane×Plane) : ℝ := Complex.arg (p.1*star p.2)

private theorem relativePhase_c1 {p : Plane×Plane} (hp : 0<(p.1*star p.2).im) :
    ContDiffAt ℝ 1 relativePhase p := by
  change ContDiffAt ℝ 1 (fun q : Plane×Plane=>Complex.arg (q.1*star q.2)) p
  have hq : ContDiffAt ℝ 1 (fun q : Plane×Plane=>q.1*star q.2) p :=
    contDiffAt_fst.mul (Complex.conjCLE.contDiff.contDiffAt.comp p contDiffAt_snd)
  have hs : p.1*star p.2∈Complex.slitPlane := by
    exact Or.inr hp.ne'
  have hh := ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp p hq
  simpa only [relativePhase,Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
    Complex.imCLM.contDiff.contDiffAt.comp p hh

private theorem negative_polar {z w : Plane} {α : ℝ} (hz : z≠0)
    (hpolar : z=(‖z‖ : ℂ)*phase α) :
    w=(‖w‖ : ℂ)*phase (α-relativePhase (z,w)) := by
  have hp := (Complex.norm_mul_exp_arg_mul_I (z*star w)).symm
  change z*star w=(‖z*star w‖ : ℂ)*Complex.exp ((relativePhase (z,w) : ℂ)*Complex.I) at hp
  have he : (‖z‖ : ℂ)*(phase α*star w)=
      (‖z‖ : ℂ)*((‖w‖ : ℂ)*phase (relativePhase (z,w))) := by
    calc
      _=((‖z‖ : ℂ)*phase α)*star w := (mul_assoc _ _ _).symm
      _=z*star w := by rw [←hpolar]
      _=_ := hp
      _=_ := by simp only [norm_mul,norm_star,Complex.ofReal_mul,phase,mul_assoc,mul_comm Complex.I]
  have hEq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) he
  have hReal : star (‖w‖ : ℂ)=(‖w‖ : ℂ) := Complex.conj_ofReal _
  have hs : phase (-α)*w=(‖w‖ : ℂ)*phase (-relativePhase (z,w)) := by
    simpa only [star_mul,phase_star,star_star,hReal,mul_comm] using congrArg star hEq
  have hOne : phase α*phase (-α)=1 := by
    rw [phase_mul,add_neg_cancel]
    simp only [phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  calc
    w=(phase α*phase (-α))*w := by rw [hOne,one_mul]
    _=phase α*(phase (-α)*w) := mul_assoc _ _ _
    _=phase α*((‖w‖ : ℂ)*phase (-relativePhase (z,w))) := by rw [hs]
    _=(‖w‖ : ℂ)*(phase α*phase (-relativePhase (z,w))) := mul_left_comm _ _ _
    _=_ := by rw [phase_mul,sub_eq_add_neg]

private theorem relativePhase_jet {z w : ℝ→Plane} {z' w' : Plane} {t : ℝ}
    (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t)
    (hp : 0<(z t*star (w t)).im) :
    HasDerivAt (fun s=>relativePhase (z s,w s)) ((z'/z t).im-(w'/w t).im) t := by
  have hnz : z t≠0 := by intro h;simp only [h,zero_mul,Complex.zero_im] at hp;exact hp.false
  have hnw : w t≠0 := by intro h;simp only [h,star_zero,mul_zero,Complex.zero_im] at hp;exact hp.false
  have hc : HasDerivAt (fun s=>star (w s)) (star w') t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hw
  have hLog := (hz.mul hc).clog_real (show z t*star (w t)∈Complex.slitPlane from Or.inr hp.ne')
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hLog
  have hFrac : (z'*star (w t)+z t*star w')/(z t*star (w t))=z'/z t+star (w'/w t) := by
    rw [star_div₀]
    field_simp [hnz,star_ne_zero.mpr hnw]
    rw [add_div,mul_div_cancel_right₀ _ (star_ne_zero.mpr hnw)]
  have hh : HasDerivAt (fun s=>relativePhase (z s,w s))
      ((z'*star (w t)+z t*star w')/(z t*star (w t))).im t := by
    simpa only [relativePhase,Function.comp_def,Pi.mul_apply,Complex.imCLM_apply,Complex.log_im] using him
  apply hh.congr_deriv
  rw [hFrac]
  simp only [Complex.add_im,Complex.star_def,Complex.conj_im,sub_eq_add_neg]

private theorem axis_phase_ac {S α₀ : ℝ} (hS : 0<S) {z : ℝ→Plane}
    (hzAC : AbsolutelyContinuousOnInterval z 0 S)
    (hnz : ∀t∈Icc 0 S,z t≠0) (hzD : ContDiffOn ℝ 1 z (Ioo 0 S))
    (hphase : z 0=(‖z 0‖ : ℂ)*Complex.exp ((α₀ : ℂ)*Complex.I)) :
    ∃ α : ℝ→ℝ, AbsolutelyContinuousOnInterval α 0 S ∧ α 0=α₀ ∧
      (∀t∈Icc 0 S,z t=(‖z t‖ : ℂ)*Complex.exp ((α t : ℂ)*Complex.I)) ∧
      ContDiffOn ℝ 1 α (Ioo 0 S) ∧
      (∀t∈Ioo 0 S,HasDerivAt α (deriv z t/z t).im t) ∧
      IntervalIntegrable (fun t=>(deriv z t/z t).im) volume 0 S := by
  have hzC : ContinuousOn z (Icc 0 S) := by
    simpa only [uIcc_of_le hS.le] using hzAC.continuousOn
  obtain ⟨α,hαC,hα0,hpolar,hαD,hαJet⟩ := IntervalAngleLift.exists_phase hS.le hzC hnz hzD hphase
  have hdI : Integrable (deriv z) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    (integrable_norm_iff (aestronglyMeasurable_deriv _ _)).mp
      (CompactLabelScalarMaximum.integrable_norm_deriv hS hzAC)
  have hdInt : IntervalIntegrable (deriv z) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hdI
  have hiC : ContinuousOn z⁻¹ (uIcc 0 S) := by
    simpa only [uIcc_of_le hS.le] using hzC.inv₀ hnz
  have hDiv : IntervalIntegrable (fun t=>deriv z t/z t) volume 0 S := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using hdInt.mul_continuousOn hiC
  have hRate : IntervalIntegrable (fun t=>(deriv z t/z t).im) volume 0 S :=
    ⟨Complex.imCLM.integrable_comp hDiv.1,Complex.imCLM.integrable_comp hDiv.2⟩
  have hIntegral (t : ℝ) (ht : t∈Icc 0 S) :
      α t=α 0+∫s in 0..t,(deriv z s/z s).im := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hαC.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs=>hαJet s ⟨hs.1,hs.2.trans_le ht.2⟩)
      (hRate.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hS.le];exact Icc_subset_Icc le_rfl ht.2))
    rw [hh,←add_sub_assoc,add_sub_cancel_left]
  have hPrim := hRate.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hConst : AbsolutelyContinuousOnInterval (fun _ : ℝ=>α 0) 0 S :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ=>α 0)).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨α,TransportMoment.absolutelyContinuousOnInterval_congr (hConst.add hPrim) ?_,hα0,hpolar,hαD,hαJet,hRate⟩
  intro t ht
  exact (hIntegral t (by simpa only [uIcc_of_le hS.le] using ht)).symm

theorem exists_common_phase {S θ₀ : ℝ} (hS : 0<S) {z w : ℝ→Plane}
    (hzAC : AbsolutelyContinuousOnInterval z 0 S) (hwAC : AbsolutelyContinuousOnInterval w 0 S)
    (hzD : ContDiffOn ℝ 1 z (Ioo 0 S)) (hwD : ContDiffOn ℝ 1 w (Ioo 0 S))
    (hC : ∀t∈Icc 0 S,0<(z t*star (w t)).im)
    (hbase : z 0=(‖z 0‖ : ℂ)*phase (θ₀+relativePhase (z 0,w 0)/2)) :
    ∃ θ : ℝ→ℝ, AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc 0 S) ∧
      θ 0=θ₀ ∧ ContDiffOn ℝ 1 θ (Ioo 0 S) ∧
      (∀t∈Icc 0 S,
        z t=(‖z t‖ : ℂ)*phase (θ t+relativePhase (z t,w t)/2) ∧
        w t=(‖w t‖ : ℂ)*phase (θ t-relativePhase (z t,w t)/2)) ∧
      ∀t∈Ioo 0 S,HasDerivAt θ (((deriv z t/z t).im+(deriv w t/w t).im)/2) t := by
  let U : Set (Plane×Plane) := {p|0<(p.1*star p.2).im}
  let Φ : ℝ→ℝ := fun t=>relativePhase (z t,w t)
  have hU : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_im.comp (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd)))
  have hφ : ContDiffOn ℝ 1 relativePhase U := fun p hp=>(relativePhase_c1 hp).contDiffWithinAt
  have hPairAC := Euler.absolutelyContinuousOnInterval_prodMk hzAC hwAC
  have hRange : MapsTo (fun t=>(z t,w t)) (uIcc 0 S) U :=
    fun t ht=>hC t (by simpa only [uIcc_of_le hS.le] using ht)
  have hΦAC : AbsolutelyContinuousOnInterval Φ 0 S := by
    exact LocalACScalarComposition.comp_contDiffOn
      (γ:=fun t=>(z t,w t)) (φ:=relativePhase) (U:=U) (a:=0) (b:=S) hPairAC hU hφ hRange
  have hΦD : ContDiffOn ℝ 1 Φ (Ioo 0 S) :=
    hφ.comp (hzD.prodMk hwD) (fun t ht=>hC t ⟨ht.1.le,ht.2.le⟩)
  have hnz (t : ℝ) (ht : t∈Icc 0 S) : z t≠0 := by
    intro h
    have hh:=hC t ht
    simp only [h,zero_mul,Complex.zero_im] at hh
    exact hh.false
  have hb : z 0=(‖z 0‖ : ℂ)*Complex.exp (((θ₀+Φ 0/2 : ℝ) : ℂ)*Complex.I) := by
    simpa only [Φ,phase,mul_comm Complex.I] using hbase
  obtain ⟨α,hαAC,hα0,hαpolar,hαD,hαJet,_⟩ := axis_phase_ac (α₀:=θ₀+Φ 0/2) hS hzAC hnz hzD hb
  let θ : ℝ→ℝ := fun t=>α t-Φ t/2
  have hHalfAC : AbsolutelyContinuousOnInterval (fun t=>Φ t/2) 0 S := by
    simpa only [div_eq_mul_inv,mul_comm] using hΦAC.const_mul ((2 : ℝ)⁻¹)
  have hθAC : AbsolutelyContinuousOnInterval θ 0 S := hαAC.sub hHalfAC
  refine ⟨θ,hθAC,?_,?_,hαD.sub (hΦD.div_const 2),?_,?_⟩
  · simpa only [uIcc_of_le hS.le] using hθAC.continuousOn
  · dsimp only [θ]
    rw [hα0]
    exact add_sub_cancel_right _ _
  · intro t ht
    have hαp : z t=(‖z t‖ : ℂ)*phase (α t) := by
      simpa only [phase,mul_comm Complex.I] using hαpolar t ht
    constructor
    · change z t=(‖z t‖ : ℂ)*phase ((α t-Φ t/2)+Φ t/2)
      rwa [sub_add_cancel]
    · have he : (α t-Φ t/2)-Φ t/2=α t-Φ t := by ring
      change w t=(‖w t‖ : ℂ)*phase ((α t-Φ t/2)-Φ t/2)
      rw [he]
      exact negative_polar (hnz t ht) hαp
  · intro t ht
    have hz := (hzD.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    have hw := (hwD.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    have hΦJet := relativePhase_jet hz.hasDerivAt hw.hasDerivAt (hC t ⟨ht.1.le,ht.2.le⟩)
    exact ((hαJet t ht).sub (hΦJet.div_const 2)).congr_deriv (by ring)

end EulerLean.Patch.SourceCommonPhasePaths
