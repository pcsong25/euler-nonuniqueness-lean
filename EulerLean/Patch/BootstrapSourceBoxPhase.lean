import EulerLean.Patch.BootstrapRetainedParameters
import EulerLean.Patch.SourceCommonPhaseReconstruction
import EulerLean.Vortex.SourceQuietChartClosure

/-! A single anchored real phase along any continuous path in the closed
source chart. The positive physical axis is lifted by the logarithm
covering; its half relative angle reconstructs both signed axes. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSourceBoxPhase
open Set Euler Vortex FullChartSmooth Reconstruction SourceCommonPhasePaths LocalChart ForwardChart
open private exists_log from EulerLean.Vortex.IntervalAngleLift
open private relativePhase_c1 negative_polar from EulerLean.Patch.SourceCommonPhasePaths
open private same_angle from EulerLean.Patch.BootstrapRetainedParameters

def coordinates (x:AxesOffset) (θ:ℝ):Parameters:=
  ((Intrinsic.A x.1.1 x.1.2,ActualSaddle.U x.1.1 x.1.2,ActualSaddle.V x.1.1 x.1.2),(θ,x.2))

theorem exists_path_on_charts {T:ℝ} (hT:0≤T) (γ:ℝ→AxesOffset) (hc:ContinuousOn γ (Icc (0:ℝ) T))
    (dom:∀t∈Icc (0:ℝ) T,∃a:ℝ,γ t∈physicalDomain a):
    ∃θ:ℝ→ℝ,ContinuousOn θ (Icc (0:ℝ) T) ∧ θ 0=Complex.arg (γ 0).1.1-relativePhase (γ 0).1/2 ∧
    (∀t∈Icc (0:ℝ) T,γ t=inverseTuple (coordinates (γ t) (θ t))) ∧
    ContinuousOn (fun t=>coordinates (γ t) (θ t)) (Icc (0:ℝ) T):=by
  let z:=fun t=>(γ t).1.1
  let φ:=fun t=>relativePhase (γ t).1
  have nonzero (t:ℝ) (ht:t∈Icc (0:ℝ) T):z t≠0:=
    (physical_nonzero _ _ (dom t ht).choose_spec).1
  obtain ⟨F,hF,hF0,he⟩:=exists_log hT hc.fst.fst nonzero (Complex.exp_log (nonzero 0 ⟨le_rfl,hT⟩))
  have polar (t:ℝ) (ht:t∈Icc (0:ℝ) T):z t=(‖z t‖:ℂ)*phase (F t).im:=by
    have hn:Real.exp (F t).re=‖z t‖:=by simpa only [Complex.norm_exp] using congrArg norm (he t ht)
    calc
      _=Complex.exp (F t):=(he t ht).symm
      _=Complex.exp (((F t).re:ℂ)+((F t).im:ℂ)*Complex.I):=congrArg Complex.exp (Complex.re_add_im (F t)).symm
      _=_:=by rw [Complex.exp_add,←Complex.ofReal_exp,hn,phase,mul_comm Complex.I]
  have hφ:ContinuousOn φ (Icc (0:ℝ) T):=by
    intro t ht
    have hIm:0<((γ t).1.1*star (γ t).1.2).im:=pos_of_mul_pos_right (dom t ht).choose_spec.2.1 (by norm_num:(0:ℝ)≤2)
    exact (relativePhase_c1 hIm).continuousAt.comp_continuousWithinAt (f:=fun u=> (γ u).1) (hc.fst t ht)
  let θ:=fun t=>(F t).im-φ t/2
  have hθ:ContinuousOn θ (Icc (0:ℝ) T):=(Complex.continuous_im.comp_continuousOn hF).sub (hφ.div_const 2)
  have shape:ContinuousOn (fun t=>(forward 0 (γ t)).1) (Icc (0:ℝ) T):=by
    intro t ht
    obtain ⟨α,hα⟩:=dom t ht
    have hf:=((contDiffOn_forward_physicalDomain α).continuousOn _ hα).continuousAt ((isOpen_physicalDomain α).mem_nhds hα)
    exact (hf.comp_continuousWithinAt (hc t ht)).fst
  refine ⟨θ,hθ,?_,?_,shape.prodMk (hθ.prodMk hc.snd)⟩
  · change (F 0).im-φ 0/2=_
    rw [hF0,Complex.log_im]
  · intro t ht
    have hd:=(dom t ht).choose_spec
    apply (SourceCommonPhaseReconstruction.inverseTuple_of_polars (θ t) hd.1 hd.2.1 ?_ ?_).symm
    · change _=_*phase ((F t).im-φ t/2+φ t/2)
      rw [sub_add_cancel]
      exact polar t ht
    · have hw:=negative_polar (w:=(γ t).1.2) (nonzero t ht) (polar t ht)
      change _=_*phase ((F t).im-φ t/2-φ t/2)
      rw [show (F t).im-φ t/2-φ t/2=(F t).im-φ t by ring]
      exact hw

theorem unique {T:ℝ} (hT:0≤T) {γ:ℝ→AxesOffset} {θ ψ:ℝ→ℝ}
    (box:∀t∈Icc (0:ℝ) T,γ t∈SourceQuietChartClosure.sourceBox)
    (hθ:ContinuousOn θ (Icc (0:ℝ) T)) (hψ:ContinuousOn ψ (Icc (0:ℝ) T)) (anchor:θ 0=ψ 0)
    (recθ:∀t∈Icc (0:ℝ) T,γ t=inverseTuple (coordinates (γ t) (θ t)))
    (recψ:∀t∈Icc (0:ℝ) T,γ t=inverseTuple (coordinates (γ t) (ψ t))):EqOn θ ψ (Icc (0:ℝ) T):=by
  refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hθ hψ ?_ (a:=0) ⟨le_rfl,hT⟩ anchor
  intro t ht
  have ha:0<Intrinsic.A (γ t).1.1 (γ t).1.2:=(SourceQuietChartClosure.physical_anchor (box t ht)).choose_spec.1
  exact same_angle ha (congrArg Prod.fst ((recθ t ht).symm.trans (recψ t ht)))

end EulerLean.Patch.BootstrapSourceBoxPhase
