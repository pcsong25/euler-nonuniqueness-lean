import EulerLean.Patch.WienerUniformRadiusLimit

/-!
# Genuine continuity of a Wiener norm at a continuously moving radius

Source PDF87 needs continuity before applying a true first-contact
bootstrap. Coefficientwise continuity and one actual uniform full norm
bound at an available radius sigma suffice, with r(t)<=beta<sigma.
No continuity of the sigma-valued state is supplied as a hypothesis.

Actual weighted summability constructs the pointwise sigma-state. Every
finite physical-coordinate projection at the MOVING radius is genuinely
continuous. The proved analytic-radius tail bound is uniformly at most
exp((beta-sigma)*N)*M, using the same state and true radius restriction.
Finite projections therefore converge uniformly in the actual complete
Wiener space. Primary continuity of uniform limits proves even the moving
restricted STATE continuous, before its norm is identified with the true
weighted series. Output summability is proved before this norm identity.

The raw-coefficient and closed-set versions expose exactly the data needed
on a compact physical time interval, including a singleton interval. No
larger-strip Banach continuity, uniform-tail, norm-continuity, time jet,
energy law, analytic continuation or completed source3.4 statement is an
input or a claim. The uniform larger-radius bound remains an honest
analytic input to be derived for the actual SAME material path.
-/

noncomputable section
namespace EulerLean.Patch.MovingWienerNormContinuity
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerRadiusCompact FourierAnalyticTail WienerProjections
open scoped Topology
local notation "E"=>Space ℤ

theorem continuous_moving_restriction {α:Type*} [TopologicalSpace α]
    {σ β M:ℝ} (hβ:β<σ) (k:ℕ) {F:α→E} (hM:∀t,‖F t‖≤M)
    (hcoeff:∀m:ℤ,Continuous (fun t=>coefficients (weight σ k) (F t) m))
    {r:α→ℝ} (hr:Continuous r) (hR:∀t,r t≤β):
    Continuous (fun t=>radiusOperator ((hR t).trans hβ.le) k (F t)) := by
  let Y:α→E:=fun t=>radiusOperator ((hR t).trans hβ.le) k (F t)
  have hPhysical (t:α):coefficients (weight (r t) k) (Y t)=coefficients (weight σ k) (F t):=
    physical_coefficients_radiusOperator _ k (F t)
  have hcoord (m:ℤ):Continuous (fun t=>(Y t) m):=by
    have he (t:α):(Y t) m=(weight (r t) k m:ℂ)*coefficients (weight σ k) (F t) m:=by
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
  have hTail (N:ℕ) (t:α):‖Y t-G N t‖≤Real.exp ((β-σ)*N)*M:=by
    have he:Y t-G N t=mask (frequencySet N:Set ℤ)ᶜ (Y t):=by
      apply sub_eq_iff_eq_add.mpr
      have hh:=mask_compl_add (frequencySet N:Set ℤ) (Y t)
      simpa only [G,finiteProjection_eq_mask,WienerProjections.operator_apply,add_comm] using hh.symm
    rw [he]
    have ht:=norm_tail_radiusOperator_le ((hR t).trans hβ.le) k N (F t)
    have hExp:Real.exp ((r t-σ)*N)≤Real.exp ((β-σ)*N):=by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hR t) σ) (by positivity)
    exact ht.trans ((mul_le_mul_of_nonneg_right hExp (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hM t) (Real.exp_pos _).le))
  have hu:TendstoUniformly G Y atTop:=by
    have hFactor:Tendsto (fun N:ℕ=>Real.exp ((β-σ)*N)*M) atTop (𝓝 0):=by
      simpa only [zero_mul] using (tendsto_tail_factor hβ).mul_const M
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hFactor).2 ε hε] with N hN
    intro t
    rw [dist_eq_norm]
    exact (hTail N t).trans_lt hN
  exact hu.continuous (Eventually.of_forall hG).frequently

theorem continuous_norm {α:Type*} [TopologicalSpace α]
    {σ β M:ℝ} (hβ:β<σ) (k:ℕ) {f:α→ℤ→ℂ}
    (hSum:∀t,Summable (fun m=>weight σ k m*‖f t m‖))
    (hM:∀t,wienerNorm σ k (f t)≤M) (hcoeff:∀m:ℤ,Continuous (fun t=>f t m))
    {r:α→ℝ} (hr:Continuous r) (hR:∀t,r t≤β):
    (∀t,Summable (fun m=>weight (r t) k m*‖f t m‖)) ∧
      Continuous (fun t=>wienerNorm (r t) k (f t)) := by
  let F:α→E:=fun t=>ofCoefficients (weight_pos σ k) (f t) (hSum t)
  have hF (t:α):coefficients (weight σ k) (F t)=f t:=
    coefficients_ofCoefficients (weight_pos σ k) (f t) (hSum t)
  have hBound (t:α):‖F t‖≤M:=by rw [norm_eq_wienerNorm,hF]; exact hM t
  have hCont:Continuous (fun t=>radiusOperator ((hR t).trans hβ.le) k (F t)):=
    continuous_moving_restriction hβ k hBound (by simpa only [hF] using hcoeff) hr hR
  have hY (t:α):coefficients (weight (r t) k) (radiusOperator ((hR t).trans hβ.le) k (F t))=f t:=by
    rw [physical_coefficients_radiusOperator,hF]
  refine ⟨fun t=>?_,?_⟩
  · simpa only [hY] using summable_coefficients (weight_pos (r t) k)
      (radiusOperator ((hR t).trans hβ.le) k (F t))
  · exact hCont.norm.congr (fun t=>by rw [norm_eq_wienerNorm,hY])

theorem continuousOn_norm {α:Type*} [TopologicalSpace α] {I:Set α}
    {σ β M:ℝ} (hβ:β<σ) (k:ℕ) {f:α→ℤ→ℂ}
    (hSum:∀t∈I,Summable (fun m=>weight σ k m*‖f t m‖))
    (hM:∀t∈I,wienerNorm σ k (f t)≤M) (hcoeff:∀m:ℤ,ContinuousOn (fun t=>f t m) I)
    {r:α→ℝ} (hr:ContinuousOn r I) (hR:∀t∈I,r t≤β):
    (∀t∈I,Summable (fun m=>weight (r t) k m*‖f t m‖)) ∧
      ContinuousOn (fun t=>wienerNorm (r t) k (f t)) I := by
  have hh:=continuous_norm (α:=I) hβ k (f:=fun t:I=>f t)
    (fun t=>hSum t t.property) (fun t=>hM t t.property)
    (fun m=>(hcoeff m).domRestrict) hr.domRestrict (fun t=>hR t t.property)
  exact ⟨fun t ht=>hh.1 ⟨t,ht⟩,continuousOn_iff_continuous_domRestrict.mpr hh.2⟩

end EulerLean.Patch.MovingWienerNormContinuity
