/-
Actual analyticity of the SAME selected area chart, source PDF84-86.
The previously proved low radial chart makes the area equation genuinely
analytic near its small fixed point. Its actual second partial is Id+Dq;
the proved derivative bound gives a Neumann-series inverse. The primary
implicit-function theorem and the selected coordinate's actual continuity
identify the SAME chart germ, without assuming differentiability or
choosing a chart separately at different derivative orders. No claim that
the low correction has zero derivative off the high subspace is made.
-/
import EulerLean.Patch.WienerLocalBanachEvolution
import EulerLean.Patch.WienerLowChartAnalytic

noncomputable section
namespace EulerLean.Patch.WienerAreaChartAnalytic
open Set Metric Filter WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability WienerAreaChart
open scoped Topology ContDiff
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0≤ρ)

def shapeDifferential (v : E) : E →L[ℂ] E := 1+fderiv ℂ (chart hρ 1) v
def nonlinear (v : E) : E := (1/2:ℂ) • high (square hρ 1 (shape hρ v))
def nonlinearDifferential (v : E) : E →L[ℂ] E :=
  (1/2:ℂ) • high.comp ((WienerLowChartAnalytic.differentialSquare hρ 1 (shape hρ v)).comp
    (shapeDifferential hρ v))

theorem hasFDerivAt_shape (v : E) (hv : ‖v‖<1/16) :
    HasFDerivAt (shape hρ) (shapeDifferential hρ v) v := by
  exact (hasFDerivAt_id v).add (WienerLowChartAnalytic.hasFDerivAt_chart hρ 1 v hv)

theorem contDiffAt_shape (v : E) (hv : ‖v‖<1/16) : ContDiffAt ℂ ω (shape hρ) v :=
  contDiffAt_id.add (WienerLowChartAnalytic.contDiffAt_chart hρ 1 v hv)

theorem hasFDerivAt_nonlinear (v : E) (hv : ‖v‖<1/16) :
    HasFDerivAt (nonlinear hρ) (nonlinearDifferential hρ v) v := by
  have hh := high.hasFDerivAt.comp v
    ((WienerLowChartAnalytic.hasFDerivAt_square hρ 1 (shape hρ v)).comp v (hasFDerivAt_shape hρ v hv))
  simpa only [nonlinear,nonlinearDifferential,Function.comp_def,ContinuousLinearMap.comp_assoc] using!
    hh.const_smul (1/2:ℂ)

theorem contDiffAt_nonlinear (v : E) (hv : ‖v‖<1/16) : ContDiffAt ℂ ω (nonlinear hρ) v := by
  have hs : ContDiff ℂ ω (square hρ 1) :=
    (productOperator hρ 1).contDiff.clm_apply contDiff_id
  exact (high.contDiff.contDiffAt.comp v (hs.contDiffAt.comp v (contDiffAt_shape hρ v hv))).const_smul (1/2:ℂ)

theorem norm_nonlinearDifferential_le (v : E) (hv : ‖v‖<1/16) :
    ‖nonlinearDifferential hρ v‖≤2*‖v‖ := by
  have hC := WienerLowChartAnalytic.norm_fderiv_chart_le hρ 1 v hv
  have hS := (shape_bounds hρ v hv.le).1
  apply (nonlinearDifferential hρ v).opNorm_le_bound (by positivity)
  intro z
  have hd : ‖shapeDifferential hρ v z‖≤(1+8*‖v‖)*‖z‖ := by
    have hh := (norm_add_le z (fderiv ℂ (chart hρ 1) v z)).trans
      (add_le_add le_rfl (((fderiv ℂ (chart hρ 1) v).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg z))))
    exact hh.trans_eq (by ring)
  have hs := WienerLowChartAnalytic.norm_differentialSquare_apply hρ 1 (shape hρ v) (shapeDifferential hρ v z)
  have hh : ‖nonlinearDifferential hρ v z‖≤(1/2:ℝ)*
      (2*‖shape hρ v‖*‖shapeDifferential hρ v z‖) := by
    change ‖(1/2:ℂ) • high (WienerLowChartAnalytic.differentialSquare hρ 1 (shape hρ v) (shapeDifferential hρ v z))‖≤_
    rw [norm_smul]
    norm_num only [norm_div,norm_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_high_le _).trans hs) (by norm_num)
  have hp : ‖shape hρ v‖*(1+8*‖v‖)≤2*‖v‖ := by
    have hf : 1+8*‖v‖≤(3/2:ℝ) := by linarith only [hv]
    have hmul := mul_le_mul hS hf (by positivity : 0≤1+8*‖v‖) (by positivity : 0≤(9/8:ℝ)*‖v‖)
    nlinarith only [hmul,norm_nonneg v]
  calc
    _ ≤ ‖shape hρ v‖*‖shapeDifferential hρ v z‖ := hh.trans_eq (by ring)
    _ ≤ (‖shape hρ v‖*(1+8*‖v‖))*‖z‖ :=
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (norm_nonneg z)

def equation (p : E × E) : E := p.2-p.1+nonlinear hρ p.2
def equationDifferential (p : E × E) : (E × E) →L[ℂ] E :=
  ContinuousLinearMap.snd ℂ E E-ContinuousLinearMap.fst ℂ E E+
    (nonlinearDifferential hρ p.2).comp (ContinuousLinearMap.snd ℂ E E)

theorem hasFDerivAt_equation (p : E × E) (hp : ‖p.2‖<1/16) :
    HasFDerivAt (equation hρ) (equationDifferential hρ p) p := by
  exact (hasFDerivAt_snd.sub hasFDerivAt_fst).add
    ((hasFDerivAt_nonlinear hρ p.2 hp).comp p hasFDerivAt_snd)

theorem contDiffAt_equation (p : E × E) (hp : ‖p.2‖<1/16) : ContDiffAt ℂ ω (equation hρ) p :=
  (contDiffAt_snd.sub contDiffAt_fst).add ((contDiffAt_nonlinear hρ p.2 hp).comp p contDiffAt_snd)

theorem equation_coordinate (g : E) (hg : ‖g‖≤1/64) : equation hρ (g,coordinate hρ g)=0 := by
  have hh := (coordinate_spec hρ g hg).2.1
  change g-nonlinear hρ (coordinate hρ g)=coordinate hρ g at hh
  change coordinate hρ g-g+nonlinear hρ (coordinate hρ g)=0
  calc
    _ = (g-nonlinear hρ (coordinate hρ g))-g+nonlinear hρ (coordinate hρ g) :=
      congrArg (fun z:E => z-g+nonlinear hρ (coordinate hρ g)) hh.symm
    _ = 0 := by abel

theorem second_partial (p : E × E) (hp : ‖p.2‖<1/16) :
    (fderiv ℂ (equation hρ) p).comp (ContinuousLinearMap.inr ℂ E E)=
      1+nonlinearDifferential hρ p.2 := by
  rw [(hasFDerivAt_equation hρ p hp).fderiv]
  ext z
  simp [equationDifferential]

theorem one_add_isInvertible (L : E →L[ℂ] E) (hn : ‖L‖<1) : (1+L).IsInvertible := by
  have hh : ‖-L‖<1 := by simpa only [norm_neg] using hn
  rw [show (1:E →L[ℂ] E)+L=1-(-L) by simp only [sub_neg_eq_add]]
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ E (Units.oneSub (-L) hh),?_⟩
  ext z
  rfl

theorem second_partial_invertible_of_bound (p : E × E) (hp : ‖p.2‖<1/16)
    (hn : ‖nonlinearDifferential hρ p.2‖<1) :
    ((fderiv ℂ (equation hρ) p).comp (ContinuousLinearMap.inr ℂ E E)).IsInvertible := by
  have he := second_partial hρ p hp
  rw [he]
  exact one_add_isInvertible _ hn

theorem second_partial_isInvertible (g : E) (hg : ‖g‖≤1/64) :
    ((fderiv ℂ (equation hρ) (g,coordinate hρ g)).comp (ContinuousLinearMap.inr ℂ E E)).IsInvertible := by
  have hc := (coordinate_spec hρ g hg).1
  have hv : ‖coordinate hρ g‖<1/16 := by linarith only [hc,hg]
  apply second_partial_invertible_of_bound hρ (g,coordinate hρ g) hv
  have hh := norm_nonlinearDifferential_le hρ _ hv
  linarith only [hh,hc,hg]

theorem continuousAt_coordinate (g : E) (hg : ‖g‖<1/64) : ContinuousAt (coordinate hρ) g := by
  apply Metric.continuousAt_iff.mpr
  intro e he
  let d := min (1/64-‖g‖) (e/2)
  have hd : 0<d := lt_min (sub_pos.mpr hg) (by positivity)
  refine ⟨d,hd,?_⟩
  intro x hx
  have hxg : ‖x-g‖<d := by simpa only [dist_eq_norm] using hx
  have hn := norm_add_le (x-g) g
  rw [sub_add_cancel] at hn
  have hxsmall : ‖x‖≤1/64 := by have hh := min_le_left (1/64-‖g‖) (e/2); linarith only [hn,hxg,hh]
  have hh := coordinate_difference hρ x g hxsmall hg.le
  rw [dist_eq_norm]
  have he' := min_le_right (1/64-‖g‖) (e/2)
  linarith only [hh,hxg,he']

theorem contDiffAt_coordinate (g : E) (hg : ‖g‖<1/64) : ContDiffAt ℂ ω (coordinate hρ) g := by
  let p : E × E := (g,coordinate hρ g)
  have hc := (coordinate_spec hρ g hg.le).1
  have hp : ‖p.2‖<1/16 := by dsimp only [p]; linarith only [hc,hg]
  have hF := contDiffAt_equation hρ p hp
  have hInv := second_partial_isInvertible hρ g hg.le
  have hn : (ω:ℕ∞ω)≠0 := by simp
  let ψ : E → E := hF.implicitFunction hn hInv
  have hψ : ContDiffAt ℂ ω ψ g := hF.contDiffAt_implicitFunction hn hInv
  have hGraph := continuousAt_id.prodMk (continuousAt_coordinate hρ g hg)
  have hLocal := hGraph.tendsto.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hInv)
  have hNear : ∀ᶠ x:E in 𝓝 g,‖x‖<1/64 := (isOpen_lt continuous_norm continuous_const).mem_nhds hg
  have hGerm : coordinate hρ =ᶠ[𝓝 g] ψ := by
    filter_upwards [hLocal,hNear] with x hx hs
    have he : equation hρ (x,coordinate hρ x)=equation hρ p := by
      rw [equation_coordinate hρ x hs.le,equation_coordinate hρ g hg.le]
    exact (hx.mp he).symm
  exact hψ.congr_of_eventuallyEq hGerm

theorem hasFDerivAt_coordinate (g : E) (hg : ‖g‖<1/64) :
    HasFDerivAt (coordinate hρ) (fderiv ℂ (coordinate hρ) g) g :=
  ((contDiffAt_coordinate hρ g hg).differentiableAt (by simp)).hasFDerivAt

theorem contDiffAt_radialState (g : E) (hg : ‖g‖<1/64) :
    ContDiffAt ℂ ω (WienerChartProfileConvergence.radialState hρ) g := by
  have hc := (coordinate_spec hρ g hg.le).1
  exact (contDiffAt_shape hρ _ (by linarith only [hc,hg])).comp g (contDiffAt_coordinate hρ g hg)

theorem hasFDerivAt_radialState (g : E) (hg : ‖g‖<1/64) :
    HasFDerivAt (WienerChartProfileConvergence.radialState hρ)
      ((shapeDifferential hρ (coordinate hρ g)).comp (fderiv ℂ (coordinate hρ) g)) g := by
  have hc := (coordinate_spec hρ g hg.le).1
  exact (hasFDerivAt_shape hρ _ (by linarith only [hc,hg])).comp g (hasFDerivAt_coordinate hρ g hg)

theorem hasDerivAt_radialState {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t)
    (hs : ‖f t‖<1/64) :
    HasDerivAt (fun s => WienerChartProfileConvergence.radialState hρ (f s))
      (shapeDifferential hρ (coordinate hρ (f t)) (fderiv ℂ (coordinate hρ) (f t) f')) t := by
  have hh := (hasFDerivAt_radialState hρ (f t) hs).restrictScalars ℝ
  exact hh.comp_hasDerivAt t hf

end EulerLean.Patch.WienerAreaChartAnalytic
