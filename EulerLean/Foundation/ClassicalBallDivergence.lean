/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import EulerLean.Foundation.BallNormalFluxDecay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Classical zero-normal-flux divergence on a genuine ball

An actual ambient C1 field has zero integral of its actual coordinate
divergence on a positive-radius Euclidean ball when its normal product
inner(F(x),x) is ZERO on the sphere. Genuine derivative integrability is
derived before compact-support integration by parts. Actual C1 bounds
and the proved normal-decay estimate supply uniform radial-collar
domination; dominated convergence then removes the genuine cutoffs.

Read-only LeanPDE provenance at pin
188c7213dc6d05ac2eb37bfaa612fac638d51d4e:
* PDE/Analysis/Calculus/EuclideanBall/NormalCutoff.lean,
  SHA256 1ac820f7aa186697f07551ce6ecd9f41042c3a42aba789c17f4f6e0968c8f79f;
* PDE/Analysis/Approximation/EndpointFlattening.lean,
  SHA256 9adfb8baea2c47417697eaf0f526a337a9fec3925876f15eab3e8d438d95f8af;
* PDE/Analysis/Calculus/SmoothTransitionDerivatives.lean,
  SHA256 9038e74e3b14b4405173d6747b4da0054b5718ff930fc66d4d835d6f91d5bd4d;
* PDE/Analysis/Calculus/IntegrationByParts/CompactSupport.lean,
  SHA256 a440a04c68efd42ee53a1a4306cd022b7050ff56148b92a175d79b55ab5051a4.

This faithfully specializes the original radial-cutoff/DCT argument to
CLASSICAL fields. Weak-derivative testing is replaced by primary genuine
compact-support C1 directional IBP; trace/Sobolev/graph machinery and CAS
are not imported. The scalar cutoff arithmetic is proved with ordinary
kernel-checked real algebra. Normal decay is separately proved from the
actual field, not supplied as a certificate. All dimensions are included;
there is no positive-dimension assumption. No private original is edited,
imported or built. License: LICENSES/LeanPDE-Apache-2.0.txt.
No determinant obstruction, fixed point, no-retraction, shooting or main
theorem conclusion is assumed or asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClassicalBallDivergence
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace NNReal
private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private theorem transition_lipschitz : ∃ C : NNReal,LipschitzWith C Real.smoothTransition := by
  obtain ⟨C,hC⟩:=(Real.smoothTransition.contDiff (n:=1)).contDiffOn
    |>.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨C,?_⟩
  have h:=hC.to_restrict.comp (LipschitzWith.projIcc (a:=0) (b:=1) zero_le_one)
  simpa only [mul_one,Function.comp_def,Set.domRestrict_apply,Real.smoothTransition.projIcc] using h

private def endpoint (L ε x:ℝ):ℝ:=Real.smoothTransition ((L-x)/ε-1)
private theorem endpoint_smooth (L ε:ℝ):ContDiff ℝ (⊤:ℕ∞) (endpoint L ε):=
  Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const ε).sub contDiff_const)
private theorem endpoint_zero {L ε x:ℝ} (hε:0<ε) (hx:L-ε≤x):endpoint L ε x=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  have hh:(L-x)/ε≤1:=(div_le_iff₀ hε).mpr (by linarith only [hx])
  linarith only [hh]
private theorem endpoint_one {L ε x:ℝ} (hε:0<ε) (hx:x≤L-2*ε):endpoint L ε x=1:=by
  apply Real.smoothTransition.one_of_one_le
  have hh:2≤(L-x)/ε:=(le_div_iff₀ hε).mpr (by linarith only [hx])
  linarith only [hh]
private theorem endpoint_deriv (L ε x:ℝ):HasDerivAt (endpoint L ε)
    (deriv Real.smoothTransition ((L-x)/ε-1)*(-1/ε)) x:=by
  have h:=((Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero _).hasDerivAt.comp x
    ((((hasDerivAt_const x L).sub (hasDerivAt_id x)).div_const ε).sub_const 1)
  simpa only [endpoint,Function.comp_def,Pi.sub_apply,id_eq,zero_sub] using! h
private theorem endpoint_deriv_bound {K:ℝ≥0} (hK:LipschitzWith K Real.smoothTransition)
    {L ε x:ℝ} (hε:0<ε):|deriv (endpoint L ε) x|≤K/ε:=by
  rw [(endpoint_deriv L ε x).deriv,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos hε,mul_one_div]
  exact div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitz hK) hε.le

private def shell (R ε:ℝ) (x:Space n):ℝ:=endpoint (R^2) ε (‖x‖^2)
private def slope (R ε:ℝ) (x:Space n):ℝ:=2*deriv (endpoint (R^2) ε) (‖x‖^2)
private theorem shell_smooth (R ε:ℝ):ContDiff ℝ (⊤:ℕ∞) (shell (n:=n) R ε):=
  (endpoint_smooth _ _).comp (contDiff_norm_sq ℝ)
private theorem shell_deriv (R ε:ℝ) (x:Space n) (v:Space n):
    fderiv ℝ (shell R ε) x v=slope R ε x*inner ℝ x v:=by
  have h:=(endpoint_deriv (R^2) ε (‖x‖^2)).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hv:=congrArg (fun A:Space n→L[ℝ]ℝ=>A v) h.fderiv
  change fderiv ℝ (shell R ε) x v=_ at hv
  have he:deriv (endpoint (R^2) ε) (‖x‖^2)=
      deriv Real.smoothTransition ((R^2-‖x‖^2)/ε-1)*(-1/ε):=(endpoint_deriv _ _ _).deriv
  rw [←he] at hv
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,innerSL_apply_apply] at hv
  rw [hv]
  dsimp only [slope]
  ring
private theorem shell_support {R ε:ℝ} (hR:0<R) (hε:0<ε):
    tsupport (shell (n:=n) R ε)⊆ball 0 R:=by
  have hs:Function.support (shell (n:=n) R ε)⊆{x|‖x‖^2≤R^2-ε}:=by
    intro x hx
    by_contra hh
    exact hx (endpoint_zero hε (le_of_lt (lt_of_not_ge hh)))
  refine (closure_minimal hs (isClosed_le (continuous_norm.pow 2) continuous_const)).trans ?_
  intro x hx
  apply mem_ball_zero_iff.mpr
  change ‖x‖^2≤R^2-ε at hx
  nlinarith only [hx,norm_nonneg x,hR,hε]
private theorem shell_one {R ε:ℝ} (hε:0<ε) {x:Space n} (hx:‖x‖^2≤R^2-2*ε):shell R ε x=1:=
  endpoint_one hε hx
private theorem slope_zero {R ε:ℝ} (hε:0<ε) {x:Space n} (hx:‖x‖^2<R^2-2*ε):slope R ε x=0:=by
  have he:endpoint (R^2) ε=ᶠ[𝓝 (‖x‖^2)] fun _=>1:=
    (eventually_lt_nhds hx).mono (fun t ht=>endpoint_one hε ht.le)
  rw [slope,he.deriv_eq,deriv_const,mul_zero]
private theorem shell_abs (R ε:ℝ) (x:Space n):|shell R ε x|≤1:=
  abs_le.mpr ⟨(by dsimp only [shell,endpoint];linarith only [Real.smoothTransition.nonneg ((R^2-‖x‖^2)/ε-1)]),
    Real.smoothTransition.le_one _⟩
private theorem slope_abs {K:ℝ≥0} (hK:LipschitzWith K Real.smoothTransition)
    {R ε:ℝ} (hε:0<ε) (x:Space n):|slope R ε x|≤2*K/ε:=by
  rw [slope,abs_mul,abs_two,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (endpoint_deriv_bound hK hε) zero_le_two

def divergence (F:EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (x:EuclideanSpace ℝ (Fin n)):ℝ:=
  ∑ i:Fin n,fderiv ℝ (fun y=>F y i) x (EuclideanSpace.single i (1:ℝ))

private theorem divergence_continuous {F:Space n→Space n} (hF:ContDiff ℝ 1 F):Continuous (divergence F):=by
  apply continuous_finsetSum
  intro i _
  have hi:ContDiff ℝ 1 (fun y=>F y i):=by
    simpa only [Function.comp_def] using! ((EuclideanSpace.proj i:Space n→L[ℝ]ℝ).contDiff.comp hF)
  exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem compact_derivative {φ:Space n→ℝ} (hφ:ContDiff ℝ 1 φ)
    (hCS:HasCompactSupport φ) (v:Space n):
    Integrable (fun x=>fderiv ℝ φ x v) volume ∧(∫ x:Space n,fderiv ℝ φ x v)=0:=by
  have hi:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hCS.fderiv_apply ℝ v)
  refine ⟨hi,?_⟩
  have h:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=(volume:Measure (Space n))) (f:=fun _=>1) (g:=φ) (v:=v)
    (by simp) (by simpa using hi)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hCS)
    (fun _ _=>differentiableAt_const _) (fun x _=>hφ.differentiable one_ne_zero x)
  simpa using h

private theorem tested_integral {F:Space n→Space n} (hF:ContDiff ℝ 1 F)
    {R ε:ℝ} (hR:0<R) (hε:0<ε):
    IntegrableOn (fun x:Space n=>∑i:Fin n,
      fderiv ℝ (fun y=>shell R ε y*F y i) x (EuclideanSpace.single i (1:ℝ))) (ball 0 R) ∧
    (∫x:Space n in ball 0 R,∑i:Fin n,
      fderiv ℝ (fun y=>shell R ε y*F y i) x (EuclideanSpace.single i (1:ℝ)))=0:=by
  let P (i:Fin n):Space n→ℝ:=fun x=>shell R ε x*F x i
  have hPC (i:Fin n):ContDiff ℝ 1 (P i):=by
    have hi:ContDiff ℝ 1 (fun y=>F y i):=by
      simpa only [Function.comp_def] using! ((EuclideanSpace.proj i:Space n→L[ℝ]ℝ).contDiff.comp hF)
    exact ((shell_smooth R ε).of_le (by simp)).mul hi
  have hPS (i:Fin n):tsupport (P i)⊆ball 0 R:=
    tsupport_mul_subset_left.trans (shell_support hR hε)
  have hPCS (i:Fin n):HasCompactSupport (P i):=
    (isCompact_closedBall (0:Space n) R).of_isClosed_subset (isClosed_tsupport _)
      ((hPS i).trans ball_subset_closedBall)
  have hDI (i:Fin n):=compact_derivative (hPC i) (hPCS i) (EuclideanSpace.single i (1:ℝ))
  have hSet (i:Fin n):(∫ x:Space n in ball 0 R,
      fderiv ℝ (P i) x (EuclideanSpace.single i (1:ℝ)))=0:=by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (hDI i).2
    · intro x hx
      have hn:x∉tsupport (P i):=fun hin=>hx (hPS i hin)
      rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]
  have hEach (i:Fin n):IntegrableOn (fun x=>fderiv ℝ (P i) x (EuclideanSpace.single i (1:ℝ))) (ball 0 R):=
    (hDI i).1.integrableOn
  refine ⟨integrable_finsetSum _ (fun i _=>hEach i),?_⟩
  rw [integral_finsetSum _ (fun i _=>hEach i)]
  exact Finset.sum_eq_zero (fun i _=>hSet i)

private theorem tested_formula {F:Space n→Space n} (hF:ContDiff ℝ 1 F) (R ε:ℝ) (x:Space n):
    (∑i:Fin n,fderiv ℝ (fun y=>shell R ε y*F y i) x (EuclideanSpace.single i (1:ℝ)))=
      slope R ε x*inner ℝ (F x) x+divergence F x*shell R ε x:=by
  have hd (i:Fin n):fderiv ℝ (fun y=>shell R ε y*F y i) x (EuclideanSpace.single i (1:ℝ))=
      shell R ε x*fderiv ℝ (fun y=>F y i) x (EuclideanSpace.single i (1:ℝ))+
        F x i*(slope R ε x*x i):=by
    have hi:ContDiff ℝ 1 (fun y=>F y i):=by
      simpa only [Function.comp_def] using! ((EuclideanSpace.proj i:Space n→L[ℝ]ℝ).contDiff.comp hF)
    rw [fderiv_fun_mul ((shell_smooth R ε).differentiable (by simp) x)
      (hi.differentiable one_ne_zero x)]
    simp only [add_apply,smul_apply,smul_eq_mul,shell_deriv,
      EuclideanSpace.inner_single_right,conj_trivial,one_mul]
  have hNormal:inner ℝ (F x) x=∑i:Fin n,F x i*x i:=by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  simp only [hd,hNormal,divergence,Finset.mul_sum,Finset.sum_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem integral_eq_zero {R:ℝ} (hR:0<R)
    {F:EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)} (hF:ContDiff ℝ 1 F)
    (hNormal:∀x:EuclideanSpace ℝ (Fin n),‖x‖=R→inner ℝ (F x) x=0):
    IntegrableOn (divergence F) (ball 0 R) ∧(∫x:EuclideanSpace ℝ (Fin n) in ball 0 R,divergence F x)=0:=by
  let B:=ball (0:Space n) R
  have hDivC:=divergence_continuous hF
  have hDivI:IntegrableOn (divergence F) B:=
    (hDivC.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space n) R)).mono_set
      ball_subset_closedBall
  obtain ⟨K,hK⟩:=transition_lipschitz
  obtain ⟨C,hC,hDecay⟩:=BallNormalFluxDecay.exists_bound hR hF hNormal
  let ε:=fun m:ℕ=>1/((m:ℝ)+1)
  have hε (m:ℕ):0<ε m:=Nat.one_div_pos_of_nat
  have hε0:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let G:=fun m:ℕ=>fun x:Space n=>∑i:Fin n,
    fderiv ℝ (fun y=>shell R (ε m) y*F y i) x (EuclideanSpace.single i (1:ℝ))
  have hGI (m:ℕ):Integrable (G m) (volume.restrict B):=(tested_integral hF hR (hε m)).1
  have hG0 (m:ℕ):(∫x:Space n in B,G m x)=0:=(tested_integral hF hR (hε m)).2
  have hFormula (m:ℕ) (x:Space n):G m x=
      slope R (ε m) x*inner ℝ (F x) x+divergence F x*shell R (ε m) x:=
    tested_formula hF R (ε m) x
  have hSlope (m:ℕ) (x:Space n) (hx:x∈B):
      |slope R (ε m) x*inner ℝ (F x) x|≤4*K*C/R:=by
    have hxR:‖x‖<R:=mem_ball_zero_iff.mp hx
    have hBound:|inner ℝ (F x) x|≤C*(R-‖x‖):=hDecay x (ball_subset_closedBall hx)
    by_cases hfar:‖x‖^2<R^2-2*ε m
    · rw [slope_zero (hε m) hfar,zero_mul,abs_zero]
      positivity
    have hShell:‖x‖^2≥R^2-2*ε m:=not_lt.mp hfar
    have hGap:(R-‖x‖)*R≤2*ε m:=by
      nlinarith only [hShell,hxR,norm_nonneg x,hR]
    have hGap':R-‖x‖≤2*ε m/R:=(le_div_iff₀ hR).mpr hGap
    rw [abs_mul]
    calc _≤(2*K/ε m)*(C*(2*ε m/R)):=mul_le_mul (slope_abs hK (hε m) x)
           (hBound.trans (mul_le_mul_of_nonneg_left hGap' hC.le)) (abs_nonneg _)
           (by positivity)
         _=4*K*C/R:=by field_simp [(hε m).ne',hR.ne'];ring
  have hConstI:Integrable (fun _:Space n=>4*(K:ℝ)*C/R) (volume.restrict B):=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall (0:Space n) R)).mono_set
      ball_subset_closedBall
  have hDomI:Integrable (fun x:Space n=>4*(K:ℝ)*C/R+‖divergence F x‖) (volume.restrict B):=
    hConstI.add hDivI.norm
  have hBound (m:ℕ):∀ᵐx ∂(volume.restrict B),‖G m x‖≤4*(K:ℝ)*C/R+‖divergence F x‖:=by
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx=>?_)
    rw [hFormula,Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (hSlope m x hx)
      (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (shell_abs R (ε m) x)))
  have hLimit:∀ᵐx ∂(volume.restrict B),Tendsto (fun m=>G m x) atTop (𝓝 (divergence F x)):=by
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx=>?_)
    have hxR:‖x‖<R:=mem_ball_zero_iff.mp hx
    have hGap:0<(R^2-‖x‖^2)/2:=by nlinarith only [hxR,norm_nonneg x,hR]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε0.eventually (gt_mem_nhds hGap)] with m hm
    have hfar:‖x‖^2<R^2-2*ε m:=by linarith only [hm]
    rw [hFormula,slope_zero (hε m) hfar,shell_one (hε m) hfar.le,zero_mul,zero_add,mul_one]
  have ht:=tendsto_integral_of_dominated_convergence _ (fun m=>(hGI m).aestronglyMeasurable)
    hDomI hBound hLimit
  simp only [hG0] at ht
  exact ⟨hDivI,tendsto_nhds_unique ht tendsto_const_nhds⟩

end EulerLean.ClassicalBallDivergence
