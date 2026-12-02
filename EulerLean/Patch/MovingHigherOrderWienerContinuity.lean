import EulerLean.Patch.MovingHigherWienerContinuity
import EulerLean.Patch.WienerOrderRestriction

/-!
# Moving weighted-state continuity from one genuine higher order

Source PDF87, including the permitted initial radius 1/4. A uniform true
order-(k+1) weighted sum gives the actual order-k Fourier tail bound
M/(1+N), even at the SAME radius. Finite moving weighted coordinates are
continuous from the physical modes and the target radius. Their uniform
limit is therefore a genuine continuous path in complete l1.

The available radius may vary without being continuous. Only the target
radius is continuous and no positive analytic gap is needed. Actual sums
precede coefficient-state construction and norm identification. No norm
continuity, inverse restriction or dynamical conclusion is an input.
-/

noncomputable section
namespace EulerLean.Patch.MovingHigherOrderWienerContinuity
open Set Filter Metric CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open WienerRadiusCompact FourierAnalyticTail WienerProjections
open scoped Topology
local notation "E"=>Space ℤ

theorem norm_tail_order_le (ρ:ℝ) (k N:ℕ) (g:E):
    ‖mask (frequencySet N:Set ℤ)ᶜ (WienerOrderRestriction.operator ρ k g)‖≤
      (1/((N:ℝ)+1))*‖g‖:=by
  have hp:0≤1/((N:ℝ)+1):=by positivity
  have hh:‖mask (frequencySet N:Set ℤ)ᶜ (WienerOrderRestriction.operator ρ k g)‖≤
      ‖((1/((N:ℝ)+1):ℝ):ℂ) • g‖:=by
    apply lp.norm_mono (by norm_num)
    intro m
    by_cases hm:m∈frequencySet N
    · simp only [mask_apply,mem_compl_iff,Finset.mem_coe,hm,not_true_eq_false,
        indicator_of_notMem,not_false_eq_true,norm_zero]
      exact norm_nonneg _
    · have hN : (N:ℝ) < |(m:ℝ)| :=abs_lt_of_not_mem_frequencySet hm
      have hW:weight ρ (k+1) m=(1+|(m:ℝ)|)*weight ρ k m:=by
        unfold weight
        rw [pow_succ]
        ring
      have hRatio:weight ρ k m/weight ρ (k+1) m≤1/((N:ℝ)+1):=by
        apply (div_le_div_iff₀ (weight_pos ρ (k+1) m) (by positivity)).mpr
        rw [one_mul,hW]
        nlinarith only [mul_le_mul_of_nonneg_right hN.le (weight_pos ρ k m).le]
      change ‖((frequencySet N:Set ℤ)ᶜ.indicator (fun m=>
        ((weight ρ k m/weight ρ (k+1) m:ℝ):ℂ)*g m)) m‖≤
        ‖((1/((N:ℝ)+1):ℝ):ℂ)*g m‖
      simp only [mem_compl_iff,Finset.mem_coe,hm,not_false_eq_true,indicator_of_mem,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
      rw [Real.norm_of_nonneg (ratio_nonneg (weight_pos ρ k) (weight_pos ρ (k+1)) m)]
      exact mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp] using hh

theorem continuous_state {α:Type*} [TopologicalSpace α] {M:ℝ} (k:ℕ)
    {σ:α→ℝ} {f:α→ℤ→ℂ}
    (hSum:∀t,Summable (fun m=>weight (σ t) (k+1) m*‖f t m‖))
    (hM:∀t,wienerNorm (σ t) (k+1) (f t)≤M)
    (hcoeff:∀m:ℤ,Continuous (fun t=>f t m)) {r:α→ℝ} (hr:Continuous r) (hle:∀t,r t≤σ t):
    ∃G:α→E,Continuous G ∧
      (∀t,Summable (fun m=>weight (r t) k m*‖f t m‖) ∧
        coefficients (weight (r t) k) (G t)=f t ∧ ‖G t‖=wienerNorm (r t) k (f t)) ∧
      Continuous (fun t=>wienerNorm (r t) k (f t)):=by
  let F:α→E:=fun t=>ofCoefficients (weight_pos (σ t) (k+1)) (f t) (hSum t)
  have hF (t:α):coefficients (weight (σ t) (k+1)) (F t)=f t:=
    coefficients_ofCoefficients (weight_pos (σ t) (k+1)) _ _
  have hBound (t:α):‖F t‖≤M:=by rw [norm_eq_wienerNorm,hF];exact hM t
  let H:α→E:=fun t=>radiusOperator (hle t) (k+1) (F t)
  let Y:α→E:=fun t=>WienerOrderRestriction.operator (r t) k (H t)
  have hPhysical (t:α):coefficients (weight (r t) k) (Y t)=f t:=by
    rw [WienerOrderRestriction.physical_coefficients,physical_coefficients_radiusOperator,hF]
  have hcoord (m:ℤ):Continuous (fun t=>(Y t) m):=by
    have he (t:α):(Y t) m=(weight (r t) k m:ℂ)*f t m:=by
      rw [←hPhysical]
      dsimp only [coefficients]
      exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (weight_pos (r t) k m).ne') _).symm
    have hw:Continuous (fun t=>weight (r t) k m):=by unfold weight;fun_prop
    exact ((Complex.continuous_ofReal.comp hw).mul (hcoeff m)).congr (fun t=>(he t).symm)
  let A:ℕ→α→E:=fun N t=>finiteProjection (frequencySet N) (Y t)
  have hA (N:ℕ):Continuous (A N):=by
    have hh:=continuous_finsetSum (frequencySet N) (fun m _=>
      (lp.singleContinuousLinearMap ℂ (fun _:ℤ=>ℂ) 1 m).continuous.comp (hcoord m))
    simpa only [A,finiteProjection,_root_.sum_apply,coordinate_apply,
      Function.comp_def,lp.singleContinuousLinearMap_apply] using! hh
  have hTail (N:ℕ) (t:α):‖Y t-A N t‖≤(1/((N:ℝ)+1))*M:=by
    have he:Y t-A N t=mask (frequencySet N:Set ℤ)ᶜ (Y t):=by
      apply sub_eq_iff_eq_add.mpr
      have hh:=mask_compl_add (frequencySet N:Set ℤ) (Y t)
      simpa only [A,finiteProjection_eq_mask,WienerProjections.operator_apply,add_comm] using hh.symm
    rw [he]
    have hH:‖H t‖≤M:=(norm_restrict_le (weight_pos (r t) (k+1))
      (weight_pos (σ t) (k+1)) (weight_mono (hle t) (k+1)) (F t)).trans (hBound t)
    exact (norm_tail_order_le (r t) k N (H t)).trans
      (mul_le_mul_of_nonneg_left hH (by positivity))
  have hu:TendstoUniformly A Y atTop:=by
    have hFactor:Tendsto (fun N:ℕ=>(1/((N:ℝ)+1))*M) atTop (𝓝 0):=by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const M
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hFactor).2 ε hε] with N hN
    intro t
    rw [dist_eq_norm]
    exact (hTail N t).trans_lt hN
  have hYC:Continuous Y:=hu.continuous (Eventually.of_forall hA).frequently
  have hNorm (t:α):‖Y t‖=wienerNorm (r t) k (f t):=by rw [norm_eq_wienerNorm,hPhysical]
  refine ⟨Y,hYC,?_,hYC.norm.congr hNorm⟩
  intro t
  exact ⟨by simpa only [hPhysical] using summable_coefficients (weight_pos (r t) k) (Y t),
    hPhysical t,hNorm t⟩

end EulerLean.Patch.MovingHigherOrderWienerContinuity
