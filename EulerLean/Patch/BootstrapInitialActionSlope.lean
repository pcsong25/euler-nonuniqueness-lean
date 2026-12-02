import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Euler.TaggedCentroidC1
import EulerLean.Patch.BootstrapInitialChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The actual action's original right derivative at physical zero.
The initial t-proportional guard uses this genuine derivative, not only
continuity of the action and the singleton action equality. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialActionSlope
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair
open HierarchySourceCurrentWeightedDefectC1 CorrectedEnergyStatic
open scoped ENNReal Topology

def rate {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (t:ℝ):ℝ:=
  let y:=axes q L n (tags h mode) t
  let v:=CenteredChart.axesCLM (fun i=>(d q L n)⁻¹ •
    (∫x:Plane,tags h mode n i t x • (h.evolution mode).velocity t x))
  2*inner ℝ y.1.1 v.1.1-2*inner ℝ y.1.2 v.1.2

/-- The extension agrees at EVERY closed physical time and its derivative
is the original physical tag velocity average, including at zero. -/
theorem extension {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ):
    ∃F:ℝ→ℝ,ContDiff ℝ 1 F ∧
      (∀t∈Icc (0:ℝ) 1,F t=action q L n (tags h mode) t) ∧
      ∀t∈Icc (0:ℝ) 1,HasDerivAt F (rate h mode n t) t:=by
  have hex:∀i:Fin 4,∃B:ℝ→Plane,ContDiff ℝ 1 B ∧
      (∀t∈Icc (0:ℝ) 1,B t=center (tags h mode n i t)) ∧
      (∀t∈Icc (0:ℝ) 1,HasDerivAt B
        (∫x:Plane,tags h mode n i t x • (h.evolution mode).velocity t x) t) ∧
      ContDiffOn ℝ 1 (fun t=>center (tags h mode n i t)) (Icc (0:ℝ) 1):=by
    intro i
    exact TaggedCentroidC1.exists_centroid_extension h3 (h.evolution mode)
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
      (a_pos q L n) (h.initialCenters mode n i) (tag_transport h mode n i)
  choose B hBC hBeq hBD hBOn using hex
  let X:=fun t=>CenteredChart.axesCLM (fun i=>(d q L n)⁻¹ • B i t)
  have hX:ContDiff ℝ 1 X:=CenteredChart.axesCLM.contDiff.comp
    (contDiff_pi.mpr (fun i=>(hBC i).const_smul _))
  let F:=fun t=>‖(X t).1.1‖^2-‖(X t).1.2‖^2
  have hF:ContDiff ℝ 1 F:=(hX.fst.fst.norm_sq ℝ).sub (hX.fst.snd.norm_sq ℝ)
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) 1):X t=axes q L n (tags h mode) t:=by
    apply congrArg CenteredChart.axesCLM
    funext i
    rw [hBeq i t ht]
    exact (BootstrapFiniteSections.normalized_center h h3 mode n i ht).symm
  refine ⟨F,hF,?_,?_⟩
  · intro t ht
    dsimp only [F]
    rw [hEq t ht]
    exact (show ∀z w:Plane,‖z‖^2-‖w‖^2=Intrinsic.A z w by
      intro z w;rw [Intrinsic.A,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]) _ _
  · intro t ht
    let v:=CenteredChart.axesCLM (fun i=>(d q L n)⁻¹ •
      (∫x:Plane,tags h mode n i t x • (h.evolution mode).velocity t x))
    have hx:HasDerivAt X v t:=CenteredChart.axesCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr (fun i=>by
        have hh:=((d q L n)⁻¹ • (ContinuousLinearMap.id ℝ Plane)).hasFDerivAt.comp_hasDerivAt t (hBD i t ht)
        simpa only [Function.comp_def,smul_apply,ContinuousLinearMap.id_apply] using hh))
    have hz:HasDerivAt (fun u=>(X u).1.1) v.1.1 t:=
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        (ContinuousLinearMap.fst ℝ (Plane×Plane) Plane)).hasFDerivAt.comp_hasDerivAt t hx
    have hw:HasDerivAt (fun u=>(X u).1.2) v.1.2 t:=
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp
        (ContinuousLinearMap.fst ℝ (Plane×Plane) Plane)).hasFDerivAt.comp_hasDerivAt t hx
    have hh:=hz.norm_sq.sub hw.norm_sq
    change HasDerivAt F _ t at hh
    simpa only [rate,hEq t ht] using hh

/-- Any strict bound on this ACTUAL initial derivative supplies the
initial linear-in-t guard on a genuine positive right neighborhood. -/
theorem eventually_linear {q L K:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (hK:|rate h mode n 0|<K):
    ∀ᶠt in 𝓝[>] (0:ℝ),|action q L n (tags h mode) t-action q L n (tags h mode) 0|<K*t:=by
  obtain ⟨F,hF,he,hd⟩:=extension h h3 mode n
  have hs:=(hd 0 ⟨le_rfl,zero_le_one⟩).hasDerivWithinAt.limsup_norm_slope_le (s:=Ioi (0:ℝ))
    (by simpa only [Real.norm_eq_abs] using hK)
  filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht hpos ht1
  change 0<t at hpos
  rw [he t ⟨hpos.le,ht1.le⟩,he 0 ⟨le_rfl,zero_le_one⟩] at ht
  have ht':|action q L n (tags h mode) t-action q L n (tags h mode) 0|/t<K:=by
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using ht
  exact (div_lt_iff₀ hpos).mp ht'

theorem prepared_action_zero {q L B ψ:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {v:VortexState} (h3:3≤q) (hp:Prepared h B v ψ) (mode:Fin 2) {n:ℕ}
    (hn:n≤N) (hm:mode=0 ∨ n<N) (hw:B*ReferenceBox.width q L n≤1/16):
    action q L n (tags h mode) 0=1:=by
  obtain ⟨u,hu,he⟩:=BootstrapInitialChart.prepared_axes hp h3 mode hn hm
  have hh:=congrArg (fun p:FullChartSmooth.Parameters=>p.1.1)
    (BootstrapInitialChart.coordinates (hu.trans hw) he).2.2.2.1
  exact hh

/-- On the original prepared chart the affine entry is literally one;
only the genuine one-time rate margin remains as a separate input. -/
theorem eventually_prepared {q L B ψ K:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {v:VortexState} (h3:3≤q) (hp:Prepared h B v ψ) (mode:Fin 2) {n:ℕ}
    (hn:n≤N) (hm:mode=0 ∨ n<N) (hw:B*ReferenceBox.width q L n≤1/16)
    (hK:|rate h mode n 0|<K):
    ∀ᶠt in 𝓝[>] (0:ℝ),|action q L n (tags h mode) t-1|<K*t:=by
  simpa only [prepared_action_zero h3 hp mode hn hm hw] using eventually_linear h h3 mode n hK

/-- An already DERIVED physical action estimate bounds the actual
one-time initial rate; it can then be placed inside a larger provisional
allowance by `eventually_linear`. -/
theorem rate_le_of_bound {q L T K:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (hT:0<T) (hT1:T≤1)
    (hBound:∀t∈Ioc (0:ℝ) T,
      |action q L n (tags h mode) t-action q L n (tags h mode) 0|≤K*t):
    |rate h mode n 0|≤K:=by
  obtain ⟨F,_,he,hd⟩:=extension h h3 mode n
  have htend:=(hd 0 ⟨le_rfl,zero_le_one⟩).tendsto_slope_zero_right.norm
  have hle:∀ᶠt in 𝓝[>] (0:ℝ),‖t⁻¹ • (F (0+t)-F 0)‖≤K:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t ht htT
    change 0<t at ht
    have hh:=hBound t ⟨ht,htT.le⟩
    rw [zero_add,he t ⟨ht.le,htT.le.trans hT1⟩,he 0 ⟨le_rfl,zero_le_one⟩,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos ht,Real.norm_eq_abs]
    exact (mul_comm _ _).le.trans ((div_eq_mul_inv _ _).ge.trans ((div_le_iff₀ ht).mpr hh))
  simpa only [Real.norm_eq_abs] using le_of_tendsto htend hle

end EulerLean.Patch.BootstrapInitialActionSlope
