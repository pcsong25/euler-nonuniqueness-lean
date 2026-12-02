import EulerLean.Patch.InversePowerSecondJets
import EulerLean.Patch.SourceGroupedImpulseRemainder

/-!
# Grouped neutral estimates for the actual higher kernel coefficients

Source printed48, the orders one and two in (5.14). Whole-ball clearance
gives true source-variable C2 and both full derivative caps internally.
The actual signed impulse, both neutral-pair products and all four
variances remain. This estimates original coefficient integrals; sending
them to genuine canonical field derivatives is a separate consumer.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceFourProbabilityCoefficientFarfield
open Set Filter MeasureTheory CorrectedEnergyStatic Vortex ConfigurationField
open KernelGradient KernelSecondOperator RadialKernelJetDifference InversePowerSecondJets
open scoped ENNReal Topology

private theorem coefficient_jets (n : ℕ) (hn : n=1 ∨ n=2) {z : Plane} (hz : z≠0) :
    DifferentiableAt ℝ (inversePower n) z ∧
    HasFDerivAt (fderiv ℝ (inversePower n)) (fderiv ℝ (fderiv ℝ (inversePower n)) z) z ∧
    ‖fderiv ℝ (inversePower n) z‖≤(n+1:ℝ)/‖z‖^(n+2) ∧
    ‖fderiv ℝ (fderiv ℝ (inversePower n)) z‖≤((n+1:ℝ)*(n+2))/‖z‖^(n+3) := by
  rcases hn with rfl|rfl
  · refine ⟨(first_one hz).differentiableAt,
      by rw [(second_one hz).fderiv]; exact second_one hz,?_,?_⟩
    · convert! (norm_first_one hz).le using 1; norm_num
    · convert! norm_second_one hz using 1; norm_num
  · refine ⟨(first_two hz).differentiableAt,
      by rw [(second_two hz).fderiv]; exact second_two hz,?_,?_⟩
    · convert! (norm_first_two hz).le using 1; norm_num
    · convert! norm_second_two hz using 1; norm_num

private theorem first_source (n : ℕ) (hn : n=1 ∨ n=2) (x y : Plane) (h : x-y≠0) :
    HasFDerivAt (fun z : Plane=>inversePower n (x-z))
      (-fderiv ℝ (inversePower n) (x-y)) y := by
  convert! ((coefficient_jets n hn h).1.hasFDerivAt).comp y
    ((hasFDerivAt_id y).const_sub x) using 1
  ext v
  simp

private theorem second_source (n : ℕ) (hn : n=1 ∨ n=2) (x y : Plane) (h : x-y≠0) :
    fderiv ℝ (fderiv ℝ (fun z : Plane=>inversePower n (x-z))) y =
      fderiv ℝ (fderiv ℝ (inversePower n)) (x-y) := by
  have hd : HasFDerivAt (fun z : Plane=>-fderiv ℝ (inversePower n) (x-z))
      (fderiv ℝ (fderiv ℝ (inversePower n)) (x-y)) y := by
    convert! (((coefficient_jets n hn h).2.1).comp y
      ((hasFDerivAt_id y).const_sub x)).neg using 1
    ext v
    simp
  have he : ∀ᶠ z in 𝓝 y,x-z≠0 :=
    (continuousAt_const.sub continuousAt_id).eventually (eventually_ne_nhds h)
  apply HasFDerivAt.fderiv
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact (first_source n hn x z hz).fderiv

theorem bound {μ : Fin 4→Plane→ℝ} (hTop : ∀i,MemLp (μ i) ⊤ volume)
    (hpos : ∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass : ∀i,(∫y:Plane,μ i y)=1) {b0 x : Plane} {R ell : ℝ}
    (hR : 0≤R) (hell : 0<ell)
    (hcarrier : ∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall b0 R→μ i y=0)
    (hgap : ∀y∈Metric.closedBall b0 R,ell≤‖x-y‖) (Γ : ℝ)
    (n : ℕ) (hn : n=1 ∨ n=2) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let b:=fun i=>center (μ i)
    let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
    let I:=∫y:Plane,ω y • y
    let B:=‖GeneralPairs.d₁ b‖*(‖GeneralPairs.m₁ b-c‖+‖GeneralPairs.d₁ b‖)+
      ‖GeneralPairs.d₂ b‖*(‖GeneralPairs.m₂ b-c‖+‖GeneralPairs.d₂ b‖)+∑i:Fin 4,variance (μ i)
    (∀i,Integrable (μ i) volume ∧
      Integrable (fun y:Plane=>μ i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y • inversePower n (x-y)) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-b i‖^2) volume ∧ b i∈Metric.closedBall b0 R) ∧
    c∈Metric.closedBall b0 R ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • inversePower n (x-y)) volume ∧
    (∫y:Plane,ω y)=0 ∧ I=∑i:Fin 4,w i • b i ∧
    ‖∫y:Plane,ω y • inversePower n (x-y)‖≤
      (n+1:ℝ)*‖I‖/ell^(n+2)+((n+1:ℝ)*(n+2)) * |Γ| * B/ell^(n+3) := by
  dsimp only
  let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
  let b:=fun i=>center (μ i)
  let c:=Vortex.centroid (b 0) (b 1) (b 2) (b 3)
  let I:=∫y:Plane,ω y • y
  let V:=fun y:Plane=>inversePower n (x-y)
  have hμ (i:Fin 4):Integrable (μ i) volume:=
    (PairVariance.integrable_centered_moments (hTop i) (hcarrier i) b0).1
  have hCenter (i:Fin 4):Integrable (fun y:Plane=>μ i y • y) volume ∧
      b i∈Metric.closedBall b0 R:=by
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall
      (memLp_one_iff_integrable.mpr (hμ i)) (hTop i) (hpos i) (hmass i) hR (hcarrier i)
    exact ⟨hh.1,hh.2.2⟩
  have hc:c∈Metric.closedBall b0 R:=
    NeutralClusterVelocityTaylor.mean_mem_closedBall b (fun i=>(hCenter i).2)
  have hz (y:Plane) (hy:y∈Metric.closedBall b0 R):x-y≠0:=
    norm_pos_iff.mp (hell.trans_le (hgap y hy))
  have hV (y:Plane) (hy:y∈Metric.closedBall b0 R):ContDiffAt ℝ 2 V y:=by
    change ContDiffAt ℝ 2 (fun z:Plane=>(1:Plane)/(star (x-z))^(n+1)) y
    have hg:ContDiffAt ℝ 2 (fun z:Plane=>star (x-z)) y:=
      Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_const.sub contDiffAt_id)
    convert! (hg.pow (n+1)).inv
      (pow_ne_zero _ (star_ne_zero.mpr (hz y hy)))
      using 1
    funext z
    exact one_div _
  have hH (y:Plane) (hy:y∈Metric.closedBall b0 R):
      ‖fderiv ℝ (fderiv ℝ V) y‖≤((n+1:ℝ)*(n+2))/ell^(n+3):=by
    rw [show fderiv ℝ (fderiv ℝ V) y=fderiv ℝ (fderiv ℝ (inversePower n)) (x-y)
      from second_source n hn x y (hz y hy)]
    exact ((coefficient_jets n hn (hz y hy)).2.2.2).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hell _)
        (pow_le_pow_left₀ hell.le (hgap y hy) _))
  have hGrouped:=SourceGroupedImpulseRemainder.four_tag (convex_closedBall b0 R) hV hH
    hTop hpos hmass hR hcarrier Subset.rfl hc Γ
  have hD:‖fderiv ℝ V c‖≤(n+1:ℝ)/ell^(n+2):=by
    rw [show fderiv ℝ V c= -fderiv ℝ (inversePower n) (x-c)
      from (first_source n hn x c (hz c hc)).fderiv,norm_neg]
    exact ((coefficient_jets n hn (hz c hc)).2.2.1).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hell _)
        (pow_le_pow_left₀ hell.le (hgap c hc) _))
  refine ⟨fun i=>⟨hμ i,(hCenter i).1,(hGrouped.1 i).2.1,(hGrouped.1 i).2.2,(hCenter i).2⟩,
    hc,hGrouped.2.1,hGrouped.2.2.1,hGrouped.2.2.2.1,hGrouped.2.2.2.2.1,?_⟩
  calc
    _=‖((∫y:Plane,ω y • V y)-fderiv ℝ V c I)+fderiv ℝ V c I‖:=
      congrArg norm (sub_add_cancel _ _).symm
    _≤‖(∫y:Plane,ω y • V y)-fderiv ℝ V c I‖+‖fderiv ℝ V c I‖:=norm_add_le _ _
    _≤(((n+1:ℝ)*(n+2))/ell^(n+3)) * |Γ| * _
        +‖fderiv ℝ V c‖*‖I‖:=add_le_add hGrouped.2.2.2.2.2 (ContinuousLinearMap.le_opNorm _ _)
    _≤(((n+1:ℝ)*(n+2))/ell^(n+3)) * |Γ| * _
        +((n+1:ℝ)/ell^(n+2))*‖I‖:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    _=_:=by ring

end EulerLean.Patch.SourceFourProbabilityCoefficientFarfield
