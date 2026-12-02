/-
Continuity at a MOVING lower strip from actual MOVING higher-strip data,
source PDF86--87. The available sigma(t) need not be continuous and no
sigma-valued Banach path is assumed. Genuine weighted summability and a
uniform norm cap construct the higher state pointwise. The fixed positive
gap gives the actual analytic tail exp(-delta*N)*M, independently of t.
Finite moving-weight coordinates are continuous from r and the physical
coefficients, so their genuine uniform limit is continuous in complete lp.
The lower weighted sum exists BEFORE its norm is identified/estimated.
No reverse restriction, larger-strip path continuity, jet or PDE/energy
inequality is assumed. The final relative-set wrapper includes closed
intervals and endpoints without additional differentiability hypotheses.
-/
import EulerLean.Patch.MovingWienerNormContinuity

noncomputable section
namespace EulerLean.Patch.MovingHigherWienerContinuity
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerRadiusCompact FourierAnalyticTail WienerProjections
open scoped Topology
local notation "E"=>Space ℤ

theorem continuous_moving_restriction {α:Type*} [TopologicalSpace α]
    {δ M:ℝ} (hδ:0<δ) {σ:α→ℝ} (k:ℕ) {F:α→E} (hM:∀t,‖F t‖≤M)
    (hcoeff:∀m:ℤ,Continuous (fun t=>coefficients (weight (σ t) k) (F t) m))
    {r:α→ℝ} (hr:Continuous r) (hGap:∀t,r t+δ≤σ t):
    Continuous (fun t=>radiusOperator ((le_add_of_nonneg_right hδ.le).trans (hGap t)) k (F t)) := by
  have hR (t:α):r t≤σ t:=by linarith only [hGap t,hδ]
  let Y:α→E:=fun t=>radiusOperator (hR t) k (F t)
  have hPhysical (t:α):coefficients (weight (r t) k) (Y t)=coefficients (weight (σ t) k) (F t):=
    physical_coefficients_radiusOperator _ k (F t)
  have hcoord (m:ℤ):Continuous (fun t=>(Y t) m):=by
    have he (t:α):(Y t) m=(weight (r t) k m:ℂ)*coefficients (weight (σ t) k) (F t) m:=by
      rw [←hPhysical]
      dsimp only [coefficients]
      exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (weight_pos (r t) k m).ne') _).symm
    have hw:Continuous (fun t=>weight (r t) k m):=by unfold weight; fun_prop
    exact ((Complex.continuous_ofReal.comp hw).mul (hcoeff m)).congr (fun t=>(he t).symm)
  let G:ℕ→α→E:=fun N t=>finiteProjection (frequencySet N) (Y t)
  have hG (N:ℕ):Continuous (G N):=by
    have hh:=continuous_finsetSum (frequencySet N) (fun m _=>
      (lp.singleContinuousLinearMap ℂ (fun _:ℤ=>ℂ) 1 m).continuous.comp (hcoord m))
    simpa only [G,finiteProjection,_root_.sum_apply,coordinate_apply,
      Function.comp_def,lp.singleContinuousLinearMap_apply] using! hh
  have hTail (N:ℕ) (t:α):‖Y t-G N t‖≤Real.exp (-δ*N)*M:=by
    have he:Y t-G N t=mask (frequencySet N:Set ℤ)ᶜ (Y t):=by
      apply sub_eq_iff_eq_add.mpr
      have hh:=mask_compl_add (frequencySet N:Set ℤ) (Y t)
      simpa only [G,finiteProjection_eq_mask,WienerProjections.operator_apply,add_comm] using hh.symm
    rw [he]
    have ht:=norm_tail_radiusOperator_le (hR t) k N (F t)
    have hExp:Real.exp ((r t-σ t)*N)≤Real.exp (-δ*N):=by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith only [hGap t] : r t-σ t≤-δ) (by positivity)
    exact ht.trans ((mul_le_mul_of_nonneg_right hExp (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le))
  have hu:TendstoUniformly G Y atTop:=by
    have hFactor:Tendsto (fun N:ℕ=>Real.exp (-δ*N)*M) atTop (𝓝 0):=by
      simpa only [sub_zero,zero_mul] using (tendsto_tail_factor (by linarith only [hδ] : -δ<0)).mul_const M
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hFactor).2 ε hε] with N hN
    intro t
    rw [dist_eq_norm]
    exact (hTail N t).trans_lt hN
  exact hu.continuous (Eventually.of_forall hG).frequently

theorem continuous_state {α:Type*} [TopologicalSpace α]
    {δ M:ℝ} (hδ:0<δ) (k:ℕ) {σ:α→ℝ} {f:α→ℤ→ℂ}
    (hSum:∀t,Summable (fun m=>weight (σ t) k m*‖f t m‖))
    (hM:∀t,wienerNorm (σ t) k (f t)≤M) (hcoeff:∀m:ℤ,Continuous (fun t=>f t m))
    {r:α→ℝ} (hr:Continuous r) (hGap:∀t,r t+δ≤σ t):
    ∃G:α→E,Continuous G ∧
      (∀t,Summable (fun m=>weight (r t) k m*‖f t m‖) ∧
        coefficients (weight (r t) k) (G t)=f t ∧ ‖G t‖=wienerNorm (r t) k (f t)) ∧
      Continuous (fun t=>wienerNorm (r t) k (f t)):=by
  let F:α→E:=fun t=>ofCoefficients (weight_pos (σ t) k) (f t) (hSum t)
  have hF (t:α):coefficients (weight (σ t) k) (F t)=f t:=
    coefficients_ofCoefficients (weight_pos (σ t) k) (f t) (hSum t)
  have hBound (t:α):‖F t‖≤M:=by rw [norm_eq_wienerNorm,hF];exact hM t
  have hR (t:α):r t≤σ t:=by linarith only [hGap t,hδ]
  let G:α→E:=fun t=>radiusOperator (hR t) k (F t)
  have hGC:Continuous G:=continuous_moving_restriction hδ k hBound
    (by simpa only [hF] using hcoeff) hr hGap
  have hG (t:α):coefficients (weight (r t) k) (G t)=f t:=by
    rw [physical_coefficients_radiusOperator,hF]
  have hNorm (t:α):‖G t‖=wienerNorm (r t) k (f t):=by
    rw [norm_eq_wienerNorm,hG]
  refine ⟨G,hGC,?_,hGC.norm.congr hNorm⟩
  intro t
  refine ⟨?_,hG t,hNorm t⟩
  simpa only [hG] using summable_coefficients (weight_pos (r t) k) (G t)

theorem continuousOn_norm {α:Type*} [TopologicalSpace α] {I:Set α}
    {δ M:ℝ} (hδ:0<δ) (k:ℕ) {σ:α→ℝ} {f:α→ℤ→ℂ}
    (hSum:∀t∈I,Summable (fun m=>weight (σ t) k m*‖f t m‖))
    (hM:∀t∈I,wienerNorm (σ t) k (f t)≤M) (hcoeff:∀m:ℤ,ContinuousOn (fun t=>f t m) I)
    {r:α→ℝ} (hr:ContinuousOn r I) (hGap:∀t∈I,r t+δ≤σ t):
    (∀t∈I,Summable (fun m=>weight (r t) k m*‖f t m‖)) ∧
      ContinuousOn (fun t=>wienerNorm (r t) k (f t)) I:=by
  obtain ⟨G,hGC,hG,hNorm⟩:=continuous_state (α:=I) hδ k (f:=fun t:I=>f t)
    (fun t=>hSum t t.property) (fun t=>hM t t.property)
    (fun m=>(hcoeff m).domRestrict) hr.domRestrict (fun t=>hGap t t.property)
  exact ⟨fun t ht=>(hG ⟨t,ht⟩).1,continuousOn_iff_continuous_domRestrict.mpr hNorm⟩

end EulerLean.Patch.MovingHigherWienerContinuity
