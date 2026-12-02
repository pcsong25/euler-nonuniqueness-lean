import EulerLean.Vortex.AngleLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# One anchored real angle on a whole nonvanishing interval

Source PDF pp.12,46--47: labeled phase differences use continuous lifts.
The existing exponential covering theorem gives one actual complex logarithm
on the entire closed interval, anchored by the supplied genuine base polar
identity. The interval is convex, hence contractible and locally path connected.
No new covering, topology, path-gluing or ODE theorem is introduced.

Continuity of that lift proves equality with the normalized local logarithm
on an actual neighborhood of every interior time BEFORE differentiating.
The original path's interior C1 regularity therefore gives a true C1 real
angle and its jet Im(z'/z). Closed polar reconstruction and the initial
real phase remain exact. Degenerate intervals are included; interior jet
assertions are then empty. No endpoint or outside-interval time jet is claimed.

This is a generic one-axis geometric producer. In particular it does not
identify the prescribed rigid frequency -1/(tau*A) with an actual angular
velocity, nor claim the two-axis common-rotation/reconstruction step. It
chooses no vortex orbit, physical phase, clock or time-dependent retuning.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.IntervalAngleLift
open Set Filter
open scoped Topology

private theorem exists_log {a b : ℝ} (hab : a≤b) {z : ℝ→Plane}
    (hz : ContinuousOn z (Icc a b)) (hnz : ∀t∈Icc a b,z t≠0)
    {c : Plane} (hc : Complex.exp c=z a) :
    ∃ f : ℝ→Plane, ContinuousOn f (Icc a b) ∧ f a=c ∧
      ∀t∈Icc a b,Complex.exp (f t)=z t := by
  let : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a,le_rfl,hab⟩
  let : LocallyPathConnectedSpace (Icc a b) := (convex_Icc a b).locallyPathConnectedSpace
  let g : C(Icc a b,Plane) := ⟨fun t=>z t,continuousOn_iff_continuous_domRestrict.mp hz⟩
  obtain ⟨F,⟨hFa,hF⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (a₀ := ⟨a,le_rfl,hab⟩) (e₀ := c) hc (fun t=>by change z t≠0;exact hnz t t.property)
  let f : ℝ→Plane := fun t=>if ht:t∈Icc a b then F ⟨t,ht⟩ else 0
  have hEq (t : Icc a b) : f t=F t := by simp only [f,dif_pos t.property]
  refine ⟨f,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr (fun t=>(hEq t).symm)
  · exact (hEq ⟨a,le_rfl,hab⟩).trans hFa
  · intro t ht
    exact (congrArg Complex.exp (hEq ⟨t,ht⟩)).trans (congrFun hF ⟨t,ht⟩)

private theorem locally_eq_log_ratio {f z : ℝ→Plane} {t : ℝ}
    (hf : ContinuousAt f t) (he : ∀ᶠs in 𝓝 t,Complex.exp (f s)=z s) :
    f=ᶠ[𝓝 t](fun s=>f t+Complex.log (z s/z t)) := by
  have hzero : (f t-f t).im∈Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
  have him : ContinuousAt (fun s=>(f s-f t).im) t :=
    Complex.continuous_im.continuousAt.comp (hf.sub_const (f t))
  have hsmall := him.eventually (isOpen_Ioo.mem_nhds hzero)
  filter_upwards [he,hsmall] with s hes hs
  have hexp : Complex.exp (f s-f t)=z s/z t := by
    rw [Complex.exp_sub,hes,he.self_of_nhds]
  have hlog : Complex.log (z s/z t)=f s-f t := by
    rw [←hexp]
    exact Complex.log_exp hs.1 hs.2.le
  rw [hlog,←add_sub_assoc,add_sub_cancel_left]

private theorem exists_log_c1 {a b : ℝ} (hab : a≤b) {z : ℝ→Plane}
    (hz : ContinuousOn z (Icc a b)) (hnz : ∀t∈Icc a b,z t≠0)
    (hzD : ContDiffOn ℝ 1 z (Ioo a b)) {c : Plane} (hc : Complex.exp c=z a) :
    ∃ f : ℝ→Plane, ContinuousOn f (Icc a b) ∧ f a=c ∧
      (∀t∈Icc a b,Complex.exp (f t)=z t) ∧ ContDiffOn ℝ 1 f (Ioo a b) ∧
      ∀t∈Ioo a b,HasDerivAt f (deriv z t/z t) t := by
  obtain ⟨f,hf,hfa,he⟩ := exists_log hab hz hnz hc
  have hEach (t : ℝ) (ht : t∈Ioo a b) :
      ContDiffAt ℝ 1 f t ∧ HasDerivAt f (deriv z t/z t) t := by
    have htC : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
    have hnear := locally_eq_log_ratio
      ((hf t htC).continuousAt (Icc_mem_nhds ht.1 ht.2))
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun s hs=>he s hs))
    have hzt : z t≠0 := hnz t htC
    have hslit : z t/z t∈Complex.slitPlane := by
      simpa only [div_self hzt] using Complex.one_mem_slitPlane
    have hza := hzD.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hlog := ((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp t (hza.div_const (z t))
    have hfd := ((hza.differentiableAt (by norm_num)).hasDerivAt.div_const (z t)).clog_real hslit
    have hd : HasDerivAt (fun s=>f t+Complex.log (z s/z t)) (deriv z t/z t) t := by
      simpa only [div_self hzt,div_one] using hfd.const_add (f t)
    exact ⟨(contDiffAt_const.add hlog).congr_of_eventuallyEq hnear,
      hd.congr_of_eventuallyEq hnear⟩
  exact ⟨f,hf,hfa,he,fun t ht=>(hEach t ht).1.contDiffWithinAt,fun t ht=>(hEach t ht).2⟩

theorem exists_phase {a b α₀ : ℝ} (hab : a≤b) {z : ℝ→Plane}
    (hz : ContinuousOn z (Icc a b)) (hnz : ∀t∈Icc a b,z t≠0)
    (hzD : ContDiffOn ℝ 1 z (Ioo a b))
    (hphase : z a=(‖z a‖ : ℂ)*Complex.exp ((α₀ : ℂ)*Complex.I)) :
    ∃ θ : ℝ→ℝ, ContinuousOn θ (Icc a b) ∧ θ a=α₀ ∧
      (∀t∈Icc a b,z t=(‖z t‖ : ℂ)*Complex.exp ((θ t : ℂ)*Complex.I)) ∧
      ContDiffOn ℝ 1 θ (Ioo a b) ∧
      ∀t∈Ioo a b,HasDerivAt θ (deriv z t/z t).im t := by
  let c : Plane := (Real.log ‖z a‖ : ℂ)+(α₀ : ℂ)*Complex.I
  have hc : Complex.exp c=z a := by
    dsimp only [c]
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hnz a ⟨le_rfl,hab⟩))]
    exact hphase.symm
  obtain ⟨f,hf,hfa,he,hfD,hd⟩ := exists_log_c1 hab hz hnz hzD hc
  refine ⟨fun t=>(f t).im,Complex.continuous_im.comp_continuousOn hf,?_,?_,?_,?_⟩
  · change (f a).im=α₀
    rw [hfa]
    simp only [c,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
  · intro t ht
    have hNorm : Real.exp (f t).re=‖z t‖ := by
      simpa only [Complex.norm_exp] using congrArg norm (he t ht)
    calc
      z t=Complex.exp (f t) := (he t ht).symm
      _=Complex.exp (((f t).re : ℂ)+((f t).im : ℂ)*Complex.I) :=
        congrArg Complex.exp (Complex.re_add_im (f t)).symm
      _=(Real.exp (f t).re : ℂ)*Complex.exp (((f t).im : ℂ)*Complex.I) := by
        rw [Complex.exp_add,←Complex.ofReal_exp]
      _=_ := by rw [hNorm]
  · exact Complex.imCLM.contDiff.comp_contDiffOn hfD
  · intro t ht
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)

end EulerLean.Vortex.IntervalAngleLift
