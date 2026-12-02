/-
Honest recovery below an AVAILABLE bounded analytic strip, PDF86--87.
Actual uniform physical-mode convergence and genuine finite-family norm
bounds give limiting weighted summability BEFORE any norm comparison.
Strict-gap tails give strong continuous paths at ANY smaller radius.
An additional arbitrary intermediate gap gives order-two recovery with
the SAME physical coefficients and SAME sequence, without reselection.
No reverse restriction, larger initial strip, pointwise-membership-only
continuity inference, time jet or continuation theorem is used.
-/
import EulerLean.Patch.WienerUniformRadiusLimit
import EulerLean.Patch.WienerDerivativeGain

noncomputable section
namespace EulerLean.Patch.WienerNearRadiusRecovery
open Set Filter CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open scoped Topology
local notation "E" => Space ℤ

theorem continuous_recovery {α:Type*} [TopologicalSpace α] {ρ σ M:ℝ}
    (hrs:ρ<σ) (k:ℕ) (F:ℕ→α→E) (hC:∀n,Continuous (F n))
    (hM:∀n a,‖F n a‖≤M) {f:α→ℤ→ℂ}
    (hf:∀m,TendstoUniformly (fun n a=>coefficients (weight σ k) (F n a) m)
      (fun a=>f a m) atTop):
    ∃H:α→E,(∀a,coefficients (weight σ k) (H a)=f a ∧ ‖H a‖≤M) ∧
      Continuous (fun a=>radiusOperator hrs.le k (H a)) ∧
      TendstoUniformly (fun n a=>radiusOperator hrs.le k (F n a))
        (fun a=>radiusOperator hrs.le k (H a)) atTop := by
  obtain ⟨H,hH,hu⟩:=WienerUniformRadiusLimit.uniform_restriction hrs k hM hf
  refine ⟨H,hH,?_,hu⟩
  exact hu.continuous (Eventually.frequently (Eventually.of_forall
    (fun n=>(radiusOperator hrs.le k).continuous.comp (hC n))))

theorem second_order_recovery {α:Type*} [TopologicalSpace α] {ρ θ σ M:ℝ}
    (hrt:ρ<θ) (hts:θ<σ) (F:ℕ→α→E) (hC:∀n,Continuous (F n))
    (hM:∀n a,‖F n a‖≤M) {f:α→ℤ→ℂ}
    (hf:∀m,TendstoUniformly (fun n a=>coefficients (weight σ 1) (F n a) m)
      (fun a=>f a m) atTop):
    ∃z:α→E,Continuous z ∧
      (∀a,coefficients (weight ρ 2) (z a)=f a ∧
        ‖z a‖≤WienerDerivativeGain.gainConstant θ σ*M ∧
        Summable (fun m=>weight ρ 2 m*‖f a m‖)) ∧
      TendstoUniformly (fun n a=>WienerDerivativeGain.operator (hrt.trans hts) 1 (F n a)) z atTop := by
  let D:ℕ→α→E:=fun n a=>WienerDerivativeGain.operator hts 1 (F n a)
  have hDC (n:ℕ):Continuous (D n):=(WienerDerivativeGain.operator hts 1).continuous.comp (hC n)
  have hDM (n:ℕ) (a:α):‖D n a‖≤WienerDerivativeGain.gainConstant θ σ*M:=
    ((WienerDerivativeGain.operator hts 1).le_opNorm (F n a)).trans
      ((mul_le_mul_of_nonneg_right (WienerDerivativeGain.norm_operator_le hts 1)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hM n a)
          (WienerDerivativeGain.gainConstant_pos hts).le))
  have hdf (m:ℤ):TendstoUniformly (fun n a=>coefficients (weight θ 2) (D n a) m)
      (fun a=>f a m) atTop:=by
    simpa only [D,WienerDerivativeGain.physical_coefficients_operator] using hf m
  obtain ⟨H,hH,hCont,hu⟩:=continuous_recovery hrt 2 D hDC hDM hdf
  let z:α→E:=fun a=>radiusOperator hrt.le 2 (H a)
  have hz (a:α):coefficients (weight ρ 2) (z a)=f a:=by
    rw [physical_coefficients_radiusOperator]
    exact (hH a).1
  have he (n:ℕ) (a:α):radiusOperator hrt.le 2 (D n a)=
      WienerDerivativeGain.operator (hrt.trans hts) 1 (F n a):=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 2)
    simp only [D,physical_coefficients_radiusOperator,WienerDerivativeGain.physical_coefficients_operator]
  refine ⟨z,hCont,?_,?_⟩
  · intro a
    refine ⟨hz a,(WienerRadiusRestriction.norm_restrict_le (weight_pos ρ 2) (weight_pos θ 2)
      (weight_mono hrt.le 2) (H a)).trans (hH a).2,?_⟩
    rw [← hz a]
    exact summable_coefficients (weight_pos ρ 2) (z a)
  · simpa only [he] using hu

end EulerLean.Patch.WienerNearRadiusRecovery
