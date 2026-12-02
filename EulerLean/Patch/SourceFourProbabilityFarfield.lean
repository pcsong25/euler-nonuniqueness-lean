import EulerLean.Patch.SourceGroupedImpulseRemainder
import EulerLean.Foundation.KernelSecondOperator

/-!
# Actual neutral four-probability canonical far field

Source printed43--44 and the upper-index far-field term (5.14) on printed48.
One honest common closed source ball and its whole-ball observer gap give
the actual source-kernel C2 and Hessian internally. Original first/kernel/
square rows and genuine centroid/unsigned-mean localization precede the
grouped Taylor estimate. Both neutral-pair products and ALL variances are
retained. The genuine current signed impulse is not assumed zero.

This is STATIC order0. No flow, chart, phase, impulse/moment certificate,
Hessian cap, higher field jet, tail sum or current growth law is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceFourProbabilityFarfield
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator
open scoped ENNReal Topology

private theorem first_source (x y : Plane) (h : x-y ≠ 0) :
    HasFDerivAt (fun z : Plane => kernel (x-z)) (-gradient (x-y)) y := by
  convert! (hasFDerivAt_kernel h).comp y ((hasFDerivAt_id y).const_sub x) using 1
  ext v
  simp

private theorem second_source (x y : Plane) (h : x-y ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun z : Plane => kernel (x-z))) y = secondOperator (x-y) := by
  have hd : HasFDerivAt (fun z : Plane => -gradient (x-z)) (secondOperator (x-y)) y := by
    convert! ((hasFDerivAt_gradient h).comp y ((hasFDerivAt_id y).const_sub x)).neg using 1
    ext v
    simp
  have he : ∀ᶠ z in 𝓝 y, x-z ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually (eventually_ne_nhds h)
  apply HasFDerivAt.fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact (first_source x z hz).fderiv

/-- The actual canonical field of four signed probabilities has a dipole
term from its generated impulse and the genuine grouped neutral remainder. -/
theorem bound {μ : Fin 4→Plane→ℝ} (hTop : ∀i,MemLp (μ i) ⊤ volume)
    (hpos : ∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass : ∀i,(∫y:Plane,μ i y)=1) {b0 x : Plane} {R ell : ℝ}
    (hR : 0≤R) (hell : 0<ell)
    (hcarrier : ∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b0 R→μ i y=0)
    (hgap : ∀y∈Metric.closedBall b0 R,ell≤‖x-y‖) (Γ : ℝ) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let b:=fun i=>center (μ i)
    let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
    let I:=∫y:Plane,ω y • y
    let B:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+
      ∑i:Fin 4,variance (μ i)
    (∀i,Integrable (μ i) volume ∧
      Integrable (fun y:Plane=>μ i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-b i‖^2) volume ∧ b i∈Metric.closedBall b0 R) ∧
    c∈Metric.closedBall b0 R ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    (∫y:Plane,ω y)=0 ∧ I=∑i:Fin 4,w i • b i ∧
    ‖canonicalVelocity ω x‖≤‖I‖/ell^2+2 * |Γ| * B/ell^3 := by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  let b:=fun i=>center (μ i)
  let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
  let I:=∫y:Plane,ω y • y
  let V:=fun y:Plane=>kernel (x-y)
  have hμ (i:Fin 4):Integrable (μ i) volume:=
    (PairVariance.integrable_centered_moments (hTop i) (hcarrier i) b0).1
  have hCenter (i:Fin 4):Integrable (fun y:Plane=>μ i y • y) volume ∧
      b i∈Metric.closedBall b0 R:=by
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr (hμ i)) (hTop i) (hpos i) (hmass i) hR (hcarrier i)
    exact ⟨hh.1,hh.2.2⟩
  have hc:c∈Metric.closedBall b0 R:=
    NeutralClusterVelocityTaylor.mean_mem_closedBall b (fun i=>(hCenter i).2)
  have hn (y:Plane) (hy:y∈Metric.closedBall b0 R):x-y ≠ 0:=
    norm_pos_iff.mp (hell.trans_le (hgap y hy))
  have hV (y:Plane) (hy:y∈Metric.closedBall b0 R):ContDiffAt ℝ 2 V y:=by
    have hk:ContDiffAt ℝ 2 kernel (x-y):=(Vortex.kernel_contDiffAt (hn y hy)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
    exact hk.comp y (contDiffAt_const.sub contDiffAt_id)
  have hH (y:Plane) (hy:y∈Metric.closedBall b0 R):
      ‖fderiv ℝ (fderiv ℝ V) y‖≤2/ell^3:=by
    rw [show fderiv ℝ (fderiv ℝ V) y=secondOperator (x-y) from second_source x y (hn y hy)]
    exact (norm_secondOperator_le (x-y)).trans
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (pow_pos hell 3)
        (pow_le_pow_left₀ hell.le (hgap y hy) 3))
  have hGrouped:=SourceGroupedImpulseRemainder.four_tag (convex_closedBall b0 R) hV hH
    hTop hpos hmass hR hcarrier Subset.rfl hc Γ
  have hD:‖fderiv ℝ V c‖≤1/ell^2:=by
    rw [show fderiv ℝ V c= -gradient (x-c) from (first_source x c (hn c hc)).fderiv,
      norm_neg,norm_gradient,inv_pow,←one_div]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hell 2)
      (pow_le_pow_left₀ hell.le (hgap c hc) 2)
  refine ⟨fun i=>⟨hμ i,(hCenter i).1,(hGrouped.1 i).2.1,(hGrouped.1 i).2.2,(hCenter i).2⟩,
    hc,hGrouped.2.1,hGrouped.2.2.1,hGrouped.2.2.2.1,hGrouped.2.2.2.2.1,?_⟩
  change ‖canonicalVelocity ω x‖≤_
  calc
    _=‖((∫y:Plane,ω y • V y)-fderiv ℝ V c I)+fderiv ℝ V c I‖:=
      congrArg norm (sub_add_cancel _ _).symm
    _≤‖(∫y:Plane,ω y • V y)-fderiv ℝ V c I‖+‖fderiv ℝ V c I‖:=norm_add_le _ _
    _≤(2/ell^3) * |Γ| * _
        +‖fderiv ℝ V c‖*‖I‖:=add_le_add hGrouped.2.2.2.2.2 (ContinuousLinearMap.le_opNorm _ _)
    _≤(2/ell^3) * |Γ| * _
        +(1/ell^2)*‖I‖:=add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    _=_:=by ring

end EulerLean.Patch.SourceFourProbabilityFarfield
