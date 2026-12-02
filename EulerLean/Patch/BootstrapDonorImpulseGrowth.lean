import EulerLean.Patch.BootstrapDonorCost
import EulerLean.Patch.BootstrapDonorImpulseRate
import EulerLean.Foundation.SublinearMomentGronwall
import EulerLean.Foundation.LogDistanceAC

/-! The full-age bound (5.5) and the sharper linear bound on the
pre-entry chart. Gronwall starts at the original zero signed impulse. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorImpulse
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal
variable {q L H t:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

private theorem from_zero {I:ℝ→Plane} {T M F:ℝ} (hT:T∈Icc (0:ℝ) 1)
    (hAC:AbsolutelyContinuousOnInterval I 0 1) (h0:I 0=0) (hM:0≤M) (hF:0≤F)
    (hd:∀s∈Ioo (0:ℝ) T,HasDerivAt I (deriv I s) s ∧ ‖deriv I s‖≤M*‖I s‖+F) :
    ‖I T‖≤F*T*Real.exp (M*T) := by
  have hN:=LogDistanceAC.absolutelyContinuous_norm
    (hAC.mono (show uIcc 0 T⊆uIcc (0:ℝ) 1 from by
      rw [uIcc_of_le hT.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl hT.2))
  have hNd:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun w=>‖I w‖) (deriv (fun w=>‖I w‖) s) s:=by
    filter_upwards [hN.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with s hs hst
    exact (hs (by simpa only [uIcc_of_le hT.1] using Ioo_subset_Icc_self hst)).hasDerivAt
  have hRate:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv (fun w=>‖I w‖) s≤F+M*‖I s‖:=by
    filter_upwards [hNd,ae_restrict_mem measurableSet_Ioo] with s hs hst
    exact (LogDistanceAC.norm_derivative_le (hd s hst).1 hs).trans ((hd s hst).2.trans_eq (add_comm _ _))
  have hInt (a:ℝ):Integrable (fun _:ℝ=>a) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.1).mp intervalIntegrable_const
  have he:=SublinearMomentGronwall.linear_bound hT.1 hN hNd (hInt F) (hInt M)
    (Eventually.of_forall fun _=>hF) (Eventually.of_forall fun _=>hM) hRate T ⟨hT.1,le_rfl⟩
  simpa only [h0,norm_zero,zero_add,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm T] using he

private theorem integrate (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H)
    {D:ℝ} (hD:0≤D)
    (hcost:∀s∈Icc (0:ℝ) t,groupedCost (canonicalTags h mode) n s≤D) :
    ‖impulse q L (canonicalTags h mode) n t‖≤hessian q L n*Gamma q L n*D*t*Real.exp 64 := by
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  let M:=64*Scales.h L^beta q
  let A:=hessian q L n*Gamma q L n
  have hA:0≤A:=by dsimp only [A,hessian];positivity [h_pos L,R_pos L (n-1),Gamma_pos q L n]
  have hM:0≤M:=by dsimp only [M];positivity [h_pos L]
  have hG:=from_zero ht1 (dynamics h hg.1 mode hn).1 (hzero mode n hn) hM (mul_nonneg hA hD)
    (fun s hs=>by
      have hh:=rate hg hL hScale mode hn (t:=s) ⟨hs.1,hs.2.trans_le ht.2⟩
      exact ⟨hh.1,hh.2.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hcost s (Ioo_subset_Icc_self hs)) hA))⟩)
  have hh:Scales.h L^beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos_of_log_eight_le hL).le) (beta_pos hg.1).le
  have hM64:M≤64:=by dsimp only [M];linarith
  exact hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hM64 ht.1).trans (by linarith only [ht1.2]))) (mul_nonneg (mul_nonneg hA hD) ht.1))

theorem growth_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H) :
    let dₙ:=d q L n
    let Γ:=Gamma q L n
    ‖impulse q L (canonicalTags h mode) n t‖≤
      (BootstrapDonorCost.coefficient C r*Real.exp 64)*hessian q L n*(Γ*dₙ^2*t+Γ^2*t^2) := by
  let A:=BootstrapDonorCost.coefficient C r
  have hA:0≤A:=(BootstrapDonorCost.coefficient_pos C r).le
  have hΓ:=Gamma_pos q L n
  have he:=integrate hg hzero hL hScale mode hn ht (D:=A*((d q L n)^2+Gamma q L n*t))
    (mul_nonneg hA (add_nonneg (sq_nonneg _) (mul_nonneg hΓ.le ht.1))) (fun s hs=>
      (BootstrapDonorCost.all hg hU hδ hArc hcone mode hn ⟨hs.1,hs.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hΓ.le)) hA))
  exact he.trans_eq (by dsimp only [A];ring)

theorem growth (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hprep:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H) :
    let dₙ:=d q L n
    let Γ:=Gamma q L n
    ‖impulse q L (canonicalTags h mode) n t‖≤
      (BootstrapDonorCost.coefficient C r*Real.exp 64)*hessian q L n*(Γ*dₙ^2*t+Γ^2*t^2) := by
  exact growth_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hprep) hU hδ hArc hcone hL hScale mode hn ht

theorem on_chart_prefix_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H)
    (hpast:∀s∈Icc (0:ℝ) t,inStage q L N n H C.hStar C.Rout (tags h) mode .chart s) :
    ‖impulse q L (canonicalTags h mode) n t‖ ≤ impulseConstant*Scales.h L^beta q*R L (n-1)^(nu q-3)*
      (Gamma q L n*(d q L n)^2*t) := by
  have he:=integrate hg hzero hL hScale mode hn ht (D:=52*(d q L n)^2) (by positivity)
    (fun s hs=>BootstrapDonorCost.chart hg hU hδ hArc hcone mode hn ⟨hs.1,hs.2.trans ht.2⟩ (hpast s hs))
  exact he.trans_eq (by dsimp only [impulseConstant,hessian];ring)

theorem on_chart_prefix (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hprep:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (mode:Fin 2) (hn:n≤N) (ht:t∈Icc (0:ℝ) H)
    (hpast:∀s∈Icc (0:ℝ) t,inStage q L N n H C.hStar C.Rout (tags h) mode .chart s) :
    ‖impulse q L (canonicalTags h mode) n t‖ ≤ impulseConstant*Scales.h L^beta q*R L (n-1)^(nu q-3)*
      (Gamma q L n*(d q L n)^2*t) := by
  exact on_chart_prefix_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hprep) hU hδ hArc hcone hL hScale mode hn ht hpast

end EulerLean.Patch.BootstrapDonorImpulse
