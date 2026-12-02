import EulerLean.Patch.AdaptedParameterScalar
import EulerLean.Patch.CenteredLocalStreamC1
import EulerLean.Patch.LocalStreamSpatialContinuity

/-!
# The literal 24th adapted scalar from actual first-order time regularity

Source PDF p.78, equation (7.5). The ORIGINAL adapted scalar, finite point
streams, all center parameters and the Omega/(2*epsilon) contribution are
unchanged. Actual spatial differentiation of the finite regular stream is
proved before local C1 transfer. Only C1 of the actual exterior stream and
its ACTUAL spatial gradient are needed; pure second/third time derivatives
are never supplied or inferred.

For the genuine radial stream, those two hypotheses are DERIVED from
actual joint C1 of the original velocity, spatially smooth slices and
spatial divergence zero on the same open cylinder. The actual radial
integral and Poincare identity discharge the stream hypotheses. The full
same-domain source time bound, material-Hessian estimate, moment/support
argument and application to the original hierarchy remain separate.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedParameterScalarC1
open Set Filter Euler AdaptedRadius AdaptedParameterScalar
open scoped Topology

theorem fderiv_regularStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {a : Parameters ι} {x : Plane}
    (hsep : ∀ j ∈ Finset.univ.erase i, x ≠ a.2.1 j)
    (hΨ : DifferentiableAt ℝ (fun y => Ψ (a.1,y)) x) :
    fderiv ℝ (regularStream ε i Ψ a) x=
      (∑ j ∈ Finset.univ.erase i, ε j • fderiv ℝ G0 (x-a.2.1 j))+
        fderiv ℝ (fun y => Ψ (a.1,y)) x := by
  have hD (j : ι) (hj : j ∈ Finset.univ.erase i) :
      HasFDerivAt (fun y : Plane => ε j*G0 (y-a.2.1 j))
        (ε j • fderiv ℝ G0 (x-a.2.1 j)) x := by
    have hg := ((contDiffAt_G0 (sub_ne_zero.mpr (hsep j hj))).differentiableAt (by simp)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id,sub_zero,Function.comp_apply,id_eq] using!
      (hg.comp x ((hasFDerivAt_id x).sub_const (a.2.1 j))).const_mul (ε j)
  exact ((HasFDerivAt.fun_sum hD).add hΨ.hasFDerivAt).fderiv

theorem contDiffOn_spatialGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1,x)) p.2) U) :
    ContDiffOn ℝ 1 (fun p : Parameters ι × Plane => fderiv ℝ (regularStream ε i Ψ p.1) p.2)
      (domain i U) := by
  intro p hp
  let F (q : Parameters ι × Plane) :=
    (∑ j ∈ Finset.univ.erase i, ε j • fderiv ℝ G0 (q.2-q.1.2.1 j))+
      fderiv ℝ (fun x => Ψ (q.1.1,x)) q.2
  have hF : ContDiffAt ℝ 1 F p := by
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro j hj
      have hc : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.1 j) p :=
        (contDiffAt_apply ℝ Plane j _).comp p contDiffAt_fst.snd.fst
      have hg := (contDiffAt_G0 (sub_ne_zero.mpr ((hp.2.2 j hj).1))).fderiv_right
        (m := (1 : ℕ∞)) (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      exact (hg.comp p (contDiffAt_snd.sub hc)).const_smul (ε j)
    · exact (hG.contDiffAt (hU.mem_nhds hp.1)).comp p (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have he : (fun q : Parameters ι × Plane => fderiv ℝ (regularStream ε i Ψ q.1) q.2)
      =ᶠ[𝓝 p] F := by
    filter_upwards [(isOpen_domain i hU).mem_nhds hp] with q hq
    apply fderiv_regularStream ε i (fun j hj => (hq.2.2 j hj).1)
    exact (((hΨ.contDiffAt (hU.mem_nhds hq.1)).comp q.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
  exact (hF.congr_of_eventuallyEq he).contDiffWithinAt

theorem contDiffOn_regularStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U) :
    ContDiffOn ℝ 1 (Function.uncurry (regularStream ε i Ψ)) (domain i U) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hExt := (hΨ.contDiffAt (hU.mem_nhds hp.1)).comp p
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  change ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
    (∑ j ∈ Finset.univ.erase i, ε j*G0 (q.2-q.1.2.1 j))+Ψ (q.1.1,q.2)) p
  apply ContDiffAt.add _ hExt
  apply ContDiffAt.sum
  intro j hj
  have hc : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.1 j) p :=
    (contDiffAt_apply ℝ Plane j _).comp p contDiffAt_fst.snd.fst
  have hg := (contDiffAt_G0 (sub_ne_zero.mpr ((hp.2.2 j hj).1))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  exact contDiffAt_const.mul (hg.comp p
    (f := fun q : Parameters ι × Plane => q.2-q.1.2.1 j) (contDiffAt_snd.sub hc))

theorem contDiffOn_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1,x)) p.2) U) :
    ContDiffOn ℝ 1 (scalar ε i Ψ) (domain i U) := by
  have hReg := contDiffOn_regularStream ε i hU hΨ
  have hGrad := contDiffOn_spatialGradient ε i hU hΨ hG
  have ho := isOpen_domain i hU
  intro p hp
  have hcenter : ContDiffAt ℝ 1 (fun a : Parameters ι => a.2.1 i) p.1 :=
    (contDiffAt_apply ℝ Plane i _).comp p.1 contDiffAt_snd.fst
  have hmem : (p.1,p.1.2.1 i) ∈ domain i U :=
    ⟨hp.2.1,hp.2.1,fun j hj => ⟨(hp.2.2 j hj).2,(hp.2.2 j hj).2⟩⟩
  have hGradCenter : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      fderiv ℝ (regularStream ε i Ψ q.1) q.2) (p.1,p.1.2.1 i) :=
    hGrad.contDiffAt (ho.mem_nhds hmem)
  have hRegCenter : ContDiffAt ℝ 1 (Function.uncurry (regularStream ε i Ψ))
      (p.1,p.1.2.1 i) := hReg.contDiffAt (ho.mem_nhds hmem)
  have hD : ContDiffAt ℝ 1 (fun a : Parameters ι =>
      fderiv ℝ (regularStream ε i Ψ a) (a.2.1 i)) p.1 :=
    hGradCenter.comp p.1 (f := fun a : Parameters ι => (a,a.2.1 i))
      (contDiffAt_id.prodMk hcenter)
  have hc : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.1 i) p :=
    hcenter.comp p contDiffAt_fst
  have hz : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.2-q.1.2.1 i) p :=
    contDiffAt_snd.sub hc
  have hRx := hReg.contDiffAt (ho.mem_nhds hp)
  have hRb : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      regularStream ε i Ψ q.1 (q.1.2.1 i)) p :=
    hRegCenter.comp p (f := fun q : Parameters ι × Plane => (q.1,q.1.2.1 i))
      (contDiffAt_fst.prodMk hc)
  have hjet : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      fderiv ℝ (regularStream ε i Ψ q.1) (q.1.2.1 i) (q.2-q.1.2.1 i)) p :=
    (hD.comp p contDiffAt_fst).clm_apply hz
  have hnorm := hz.norm_sq ℝ
  have hΩ : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.2.2/2) p :=
    contDiffAt_fst.snd.snd.snd.div_const 2
  have hformula := (hnorm.pow 12).mul
    ((contDiffAt_const (c := (24 : ℝ))).mul
      ((((hRx.sub hRb).sub hjet).sub (hΩ.mul hnorm)).div_const (ε i))).exp
  apply ContDiffAt.contDiffWithinAt
  convert! hformula using 1
  exact funext (scalar_eq_physical ε i Ψ)

/-- The actual radial stream discharges BOTH scalar C1 hypotheses; no pure time second jet. -/
theorem contDiffOn_radial_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ} (hr : 0 < r)
    {V : ℝ × Plane → Plane} (hV : ContDiffOn ℝ 1 V (I ×ˢ Metric.ball b r))
    (hSlice : ∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball b r))
    (hdiv : ∀ t ∈ I, ∀ x ∈ Metric.ball b r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0) :
    ContDiffOn ℝ 1 (scalar ε i (ParametricStreamFunction.stream V b))
      (domain i (I ×ˢ Metric.ball b r)) := by
  have hP := CenteredLocalStreamC1.contDiffOn_stream hI hr hV
  have hD := LocalStreamSpatialContinuity.spatial_properties hr hSlice hdiv
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × Plane =>
      fderiv ℝ (fun x => ParametricStreamFunction.stream V b (p.1,x)) p.2)
      (I ×ˢ Metric.ball b r) :=
    (LocalStreamFunction.formMap.contDiff.comp_contDiffOn hV).congr
      (fun p hp => (hD.2 p hp).1)
  exact contDiffOn_scalar ε i (hI.prod Metric.isOpen_ball) hP hG

end EulerLean.Patch.AdaptedParameterScalarC1
