/-
Static actual-source RHS collection for PDF87--88, before the difference
energy argument. One explicit constant C(A,K) precedes every analytic
radius, scale, graph, center and exterior field. The original nonlinear
array and its exact same-field graph / same-graph field split are used.
Genuine order-two summability of the graph difference and order-one
summability of the ACTUAL RHS difference precede all norm comparisons.

The explicit G1/G2 caps K*eta^2 are honest intermediate data here. Their
application to the SAME actual evolutions still requires the absolute
bound and a FIXED analytic-gap argument; this lemma does not assume or
conclude a differential norm inequality or dynamic proportional estimate.
The source small-scale guard eta<=1 is used in collection. Only the
instantaneous translated gradient difference DeltaA appears, never its
time derivative. The circulation is the SAME epsilon with epsilon^2=1.
-/
import EulerLean.Patch.WienerActualRhsDifference

noncomputable section
namespace EulerLean.Patch.WienerSourceDifferenceTame
open Set Filter MeasureTheory Metric Euler WeightedWienerSpace CircularMultiplier WienerProjections
open WienerActualRhsDifference RadialNormalRemainder RadialExteriorMonomialBounds

def boundConstant (A K:ℝ):ℝ:=1+131072*phase 1^2*K+
  (128*RadialExteriorSeriesChange.boundConstant)*A*(1+2*K)+2000*(1+K)

theorem one_le_boundConstant {A K:ℝ} (hA:0≤A) (hK:0≤K):1≤boundConstant A K:=by
  have hC:=RadialExteriorSeriesChange.boundConstant_pos.le
  have hh:0≤131072*phase 1^2*K+(128*RadialExteriorSeriesChange.boundConstant)*A*(1+2*K)+2000*(1+K):=by positivity
  dsimp only [boundConstant]
  linarith only [hh]

private theorem collect {ρ ε A K η S₁ S₂ H₂ D₁ D₂ Δ:ℝ} (hρ:ρ≤1/4) (hε:ε^2=1)
    (hA:0≤A) (hK:0≤K) (hη:0≤η) (hη1:η≤1)
    (hS₁:0≤S₁) (hS₂:0≤S₂) (hD₁:0≤D₁) (hD₂:0≤D₂) (hΔ:0≤Δ)
    (hCap₁:S₁≤2*K*η^2) (hCap₂:S₂≤2*K*η^2) (hCapH:H₂≤K*η^2):
    65536*|ε| *phase ρ^2*(S₁*D₂+S₂*D₁)+
      (128*RadialExteriorSeriesChange.boundConstant)*A*η^2*(D₂+S₂*D₁)+
      2000*Δ*η^2*(1+H₂)≤boundConstant A K*η^2*(D₂+D₁+Δ):=by
  have hC:=RadialExteriorSeriesChange.boundConstant_pos.le
  have hAbs:|ε|=1:=by nlinarith only [sq_abs ε,hε,abs_nonneg ε]
  have hPhase:phase ρ≤phase 1:=by
    unfold phase
    have hh:Real.exp ρ≤Real.exp 1:=Real.exp_le_exp.mpr (by linarith)
    linarith only [hh]
  have hPhase₂:phase ρ^2≤phase 1^2:=
    pow_le_pow_left₀ ((phase_one_le ρ).trans' zero_le_one) hPhase 2
  have hη2:η^2≤1:=by nlinarith only [pow_le_pow_left₀ hη hη1 2]
  let D:ℝ:=D₂+D₁+Δ
  have hD:0≤D:=by dsimp only [D];positivity
  have hd1:D₁≤D:=by dsimp only [D];linarith only [hD₂,hΔ]
  have hd2:D₂≤D:=by dsimp only [D];linarith only [hD₁,hΔ]
  have hd0:Δ≤D:=by dsimp only [D];linarith only [hD₁,hD₂]
  have hS0:0≤S₁*D₂+S₂*D₁:=add_nonneg (mul_nonneg hS₁ hD₂) (mul_nonneg hS₂ hD₁)
  have hSelfInner:S₁*D₂+S₂*D₁≤2*K*η^2*D:=by
    have hh:=add_le_add (mul_le_mul_of_nonneg_right hCap₁ hD₂) (mul_le_mul_of_nonneg_right hCap₂ hD₁)
    have hsum:D₂+D₁≤D:=by dsimp only [D];linarith only [hΔ]
    have ht:=mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ)≤2*K*η^2)
    nlinarith only [hh,ht]
  have hSelf:65536*|ε| *phase ρ^2*(S₁*D₂+S₂*D₁)≤131072*phase 1^2*K*η^2*D:=by
    rw [hAbs]
    have hh:=mul_le_mul (mul_le_mul_of_nonneg_left hPhase₂ (by norm_num : (0:ℝ)≤65536))
      hSelfInner hS0 (by positivity : (0:ℝ)≤65536*phase 1^2)
    convert! hh using 1 <;> ring
  have hS₂K:S₂≤2*K:=hCap₂.trans (by nlinarith only [mul_le_mul_of_nonneg_left hη2 (by positivity : (0:ℝ)≤2*K)])
  have hHK:H₂≤K:=hCapH.trans (by nlinarith only [mul_le_mul_of_nonneg_left hη2 hK])
  have hExtInner:D₂+S₂*D₁≤(1+2*K)*D:=by
    have hh:=mul_le_mul_of_nonneg_right hS₂K hD₁
    have ht:=mul_le_mul_of_nonneg_left hd1 (by positivity : (0:ℝ)≤2*K)
    nlinarith only [hh,ht,hd2]
  have hExt:=mul_le_mul_of_nonneg_left hExtInner
    (by positivity : (0:ℝ)≤128*RadialExteriorSeriesChange.boundConstant*A*η^2)
  have hFieldInner:Δ*(1+H₂)≤(1+K)*D:=by
    have hh:=mul_le_mul_of_nonneg_left (add_le_add_left hHK 1) hΔ
    have ht:=mul_le_mul_of_nonneg_left hd0 (by positivity : (0:ℝ)≤1+K)
    nlinarith only [hh,ht]
  have hField:=mul_le_mul_of_nonneg_left hFieldInner (by positivity : (0:ℝ)≤2000*η^2)
  have hExtra:0≤η^2*D:=mul_nonneg (sq_nonneg η) hD
  dsimp only [boundConstant]
  change _≤(1+131072*phase 1^2*K+128*RadialExteriorSeriesChange.boundConstant*A*(1+2*K)+2000*(1+K))*η^2*D
  nlinarith only [hSelf,hExt,hField,hExtra]

theorem source_bound_of_graph_caps {A K:ℝ} (hA0:0≤A) (hK0:0≤K) {ρ:ℝ} (hρ:0≤ρ) (hρmax:ρ≤1/4) {ε:ℝ} (hε:ε^2=1)
    (g h:Space ℤ) (hg:‖g‖≤1/64) (hh:‖h‖≤1/64)
    (hgl:low g=0) (hhl:low h=0) (hgr:WienerReality.reality g=g) (hhr:WienerReality.reality h=h)
    (hg2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2:Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) h m‖))
    {S T:Set Plane} (hS:IsOpen S) (hT:IsOpen T) {V W:Plane→Plane}
    (hV:DifferentiableOn ℝ V S) (hW:DifferentiableOn ℝ W T)
    (hdivV:∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurlV:∀x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    (hdivW:∀x∈T,PlanarDivCurl.divergenceMap (fderiv ℝ W x)=0)
    (hcurlW:∀x∈T,PlanarConvection.curlMap (fderiv ℝ W x)=0)
    {b c:Plane} {R ΔA η:ℝ} (hR:0<R) (hballV:closedBall b R⊆S) (hballW:closedBall c R⊆T)
    (hA:∀x∈sphere b R,‖fderiv ℝ V x‖≤A)
    (hDelta:∀z∈sphere (0:Plane) R,‖fderiv ℝ V (b+z)-fderiv ℝ W (c+z)‖≤ΔA)
    (hη:0<η) (hηR:η≤R/4) (hη1:η≤1)
    (hG₁:‖g‖≤K*η^2) (hH₁:‖h‖≤K*η^2)
    (hG₂:wienerNorm ρ 2 (coefficients (weight ρ 1) g)≤K*η^2)
    (hH₂:wienerNorm ρ 2 (coefficients (weight ρ 1) h)≤K*η^2):
    Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g-h) m‖) ∧
      Summable (fun m=>weight ρ 1 m*‖(nonlinear hρ η ε V b g-nonlinear hρ η ε W c h) m‖) ∧
      wienerNorm ρ 1 (nonlinear hρ η ε V b g-nonlinear hρ η ε W c h)≤
        boundConstant A K*η^2*(wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+‖g-h‖+ΔA):=by
  have hDSum:=(sub_bound hg2 hh2).1
  rw [←WienerTimeFourierLimit.coefficients_sub (weight ρ 1) g h] at hDSum
  have hRhs:=difference_bound hρ hρmax ε g h hg hh hgl hhl hgr hhr hg2 hh2
    hS hT hV hW hdivV hcurlV hdivW hcurlW hR hballV hballW hA hDelta hη hηR
  have hz:(R:Plane)∈sphere (0:Plane) R:=by
    simp only [Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hDelta0:0≤ΔA:=(norm_nonneg _).trans (hDelta (R:Plane) hz)
  have hCap₁:‖g‖+‖h‖≤2*K*η^2:=by linarith only [hG₁,hH₁]
  have hCap₂:wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h)≤2*K*η^2:=by
    linarith only [hG₂,hH₂]
  refine ⟨hDSum,hRhs.1,hRhs.2.trans ?_⟩
  exact collect hρmax hε hA0 hK0 hη.le hη1 (add_nonneg (norm_nonneg g) (norm_nonneg h))
    (add_nonneg (wienerNorm_nonneg _ _ _) (wienerNorm_nonneg _ _ _))
    (norm_nonneg _) (wienerNorm_nonneg _ _ _) hDelta0 hCap₁ hCap₂ hH₂

end EulerLean.Patch.WienerSourceDifferenceTame
