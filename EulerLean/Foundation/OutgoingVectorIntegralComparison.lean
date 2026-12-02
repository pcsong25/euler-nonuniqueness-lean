import EulerLean.Foundation.OutgoingFeedbackDecayIntegrals
import EulerLean.Foundation.SublinearMomentGronwall

/-!
# The first-row integral comparison after outgoing triangular feedback

Source PDF42. The coefficient retains its inverse-cube decay. For each
finite query, the actual integrable right-hand side constructs an AC
majorant; true primitive AE FTC and the existing integrating factor
give the bound. No AC or derivative of the continuous subsolution is
assumed, and no constant replacement introduces exponential growth in T.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingVectorIntegralComparison
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x:ℝ→ℝ} {K C A B M T:ℝ}
    (hK:0<K) (hC:0≤C) (hA:0≤A) (hB:0≤B) (hM:0≤M) (_hT:0≤T)
    (hx:ContinuousOn x (Icc 0 T))
    (hIntegral:∀t∈Icc (0:ℝ) T,
      x t≤A+B*t+C*(∫s in 0..t,(((K+s)^3)⁻¹+M)*x s)) :
    ∀t∈Icc (0:ℝ) T,
      x t≤(A+B*t)*Real.exp (C*(1/(2*K^2)+M*t)) :=by
  intro t ht
  let g:ℝ→ℝ:=fun s=>C*(((K+s)^3)⁻¹+M)
  let P:ℝ→ℝ:=fun u=>A+B*t+∫s in 0..u,g s*x s
  have hSub:Icc (0:ℝ) t⊆Icc 0 T:=Icc_subset_Icc le_rfl ht.2
  have hPos (s:ℝ) (hs:s∈Icc (0:ℝ) t):0<K+s:=by linarith only [hK,hs.1]
  have hgC:ContinuousOn g (Icc (0:ℝ) t):=
    (((((continuousOn_const.add continuousOn_id).pow 3).inv₀
      (fun s hs=>pow_ne_zero 3 (hPos s hs).ne')).add continuousOn_const).const_mul C)
  have hgI:IntervalIntegrable g volume 0 t:=hgC.intervalIntegrable_of_Icc ht.1
  have hPI:IntervalIntegrable (fun s=>g s*x s) volume 0 t:=
    (hgC.mul (hx.mono hSub)).intervalIntegrable_of_Icc ht.1
  have hConst:AbsolutelyContinuousOnInterval (fun _:ℝ=>A+B*t) 0 t:=
    (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>A+B*t)).contDiffOn.absolutelyContinuousOnInterval
  have hPAC:AbsolutelyContinuousOnInterval P 0 t:=hConst.fun_add
    (hPI.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hJet:∀ᵐu∂((volume:Measure ℝ).restrict (Ioo 0 t)),HasDerivAt P (g u*x u) u:=by
    filter_upwards [IntegratedGronwall.ae_hasDerivAt_primitive ht.1 hPI] with u hu
    exact hu.const_add (A+B*t)
  have hg0 (u:ℝ) (hu:u∈Icc (0:ℝ) t):0≤g u:=
    mul_nonneg hC (add_nonneg (inv_nonneg.mpr (pow_nonneg (hPos u hu).le 3)) hM)
  have hXP (u:ℝ) (hu:u∈Icc (0:ℝ) t):x u≤P u:=by
    have hOriginal:=hIntegral u (hSub hu)
    have hPrimitive:(∫s in 0..u,g s*x s)=C*(∫s in 0..u,(((K+s)^3)⁻¹+M)*x s):=by
      simp only [g,mul_assoc,intervalIntegral.integral_const_mul]
    dsimp only [P]
    rw [hPrimitive]
    linarith only [hOriginal,mul_le_mul_of_nonneg_left hu.2 hB]
  have hAEg:∀ᵐu∂((volume:Measure ℝ).restrict (Icc 0 t)),0≤g u:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hg0 u hu
  have hRate:∀ᵐu∂((volume:Measure ℝ).restrict (Ioo 0 t)),g u*x u≤(0:ℝ)+g u*P u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa only [zero_add] using mul_le_mul_of_nonneg_left (hXP u (Ioo_subset_Icc_self hu))
      (hg0 u (Ioo_subset_Icc_self hu))
  have hLin:=SublinearMomentGronwall.linear_bound ht.1 hPAC hJet
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp intervalIntegrable_const)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hgI)
    (Eventually.of_forall (fun _=>le_rfl)) hAEg hRate
  have hP0:P 0=A+B*t:=by simp only [P,intervalIntegral.integral_same,add_zero]
  have hAt:P t≤(A+B*t)*Real.exp (∫s in 0..t,g s):=by
    simpa only [hP0,intervalIntegral.integral_zero,add_zero] using hLin t ⟨ht.1,le_rfl⟩
  have hCube:=OutgoingFeedbackDecayIntegrals.inverse_cube hK ht.1
  have hCost:(∫s in 0..t,g s)≤C*(1/(2*K^2)+M*t):=by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hCube.1 intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hCube.2.2 (le_of_eq (mul_comm t M))) hC
  exact (hXP t ⟨ht.1,le_rfl⟩).trans (hAt.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCost) (add_nonneg hA (mul_nonneg hB ht.1))))

end EulerLean.OutgoingVectorIntegralComparison
