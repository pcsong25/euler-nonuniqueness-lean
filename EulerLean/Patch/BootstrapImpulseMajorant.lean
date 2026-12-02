import EulerLean.Patch.BootstrapDonorImpulseGrowth
import EulerLean.Patch.BootstrapAdjacentLine

/-! Equation (5.5) for any uniform bound on the actual physical
exterior Hessian over the elapsed interval and the source macroball. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapImpulseMajorant
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1
open private from_zero from EulerLean.Patch.BootstrapDonorImpulseGrowth
open scoped ENNReal
variable {q L H t M₂:ℝ} {N j:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

def Bound (h:Pair q L N hq) (C:Constants) (b:Fin 2) (j:ℕ) (t M₂:ℝ) : Prop :=
  ∀s∈Ioo (0:ℝ) t,∀x∈Metric.closedBall (reference h b s+(R L j:Plane)) (C.δloc*R L j),
    let F:=HierarchyExteriorFiniteGradient.field q L N j strength (fun n i=>canonicalTags h b n i s)
    ‖fderiv ℝ (fderiv ℝ F) x‖≤M₂

theorem explicit_bound (hg:Regime C B r h H) (hL:Real.log 8≤L) (b:Fin 2) (hj:j≤N)
    (ht:t∈Icc (0:ℝ) H) : Bound h C b j t (BootstrapDonorImpulse.hessian q L j) := by
  intro s hs x hx
  have hsH:s∈Icc (0:ℝ) H:=⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hr:=hg.2.1.1.1
  have hm:=hg.2.1.1.2.1.le
  have hlarge:x∈Metric.ball (reference h b s+(R L j:Plane)) (2*C.δloc*R L j):=
    Metric.closedBall_subset_ball (by nlinarith only [mul_pos hr (R_pos L j)]) hx
  have ha (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have row (n:ℕ) (i:Fin 4):=BootstrapArcMaterial.probability_at hg b hsH n i
  have h1 (n:ℕ) (_:n≤N) (i:Fin 4):=memLp_one_iff_integrable.mp ((row n i).1 1)
  have hp (n:ℕ) (_:n≤N) (i:Fin 4):=(row n i).2.1
  have hmass (n:ℕ) (_:n≤N) (i:Fin 4):=(row n i).2.2.1
  have hcar (n:ℕ) (hn:n≤N) (i:Fin 4):=BootstrapChartMaterial.macro_carrier hg b hsH hn i
  cases j with
  | zero =>
    exact (HierarchyExteriorCoarseHessian.finite_field_hessian_bound hg.1 hL hr.le hm hj strength ha
      (fun n i=>canonicalTags h b n i s) (reference h b s) x h1 hp hmass hcar hlarge).2.2
  | succ k =>
    exact (HierarchyExteriorHessian.finite_field_hessian_bound hg.1 hL hr.le hm hj strength ha
      (fun n i=>canonicalTags h b n i s) (reference h b s) x h1 hp hmass hcar hlarge).2.2

theorem growth_of_zero (hg:Regime C B r h H) (hzero:BootstrapDonorImpulse.InitiallyZero h)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (b:Fin 2) (hj:j≤N) (ht:t∈Icc (0:ℝ) H)
    (hM₂:0≤M₂) (hbound:Bound h C b j t M₂) :
    let Γ:=Gamma q L j
    ‖impulse q L (canonicalTags h b) j t‖≤(BootstrapDonorCost.coefficient C r*Real.exp 64)*M₂*
      (Γ*(d q L j)^2*t+Γ^2*t^2) := by
  let μ:=canonicalTags h b
  let I:=impulse q L μ j
  let Γ:=Gamma q L j
  let M:=64*Scales.h L^beta q
  let A:=BootstrapDonorCost.coefficient C r
  let F:=fun s:ℝ=>HierarchyExteriorFiniteGradient.field q L N j strength (fun n i=>μ n i s)
  let Bcost:=A*((d q L j)^2+Γ*t)
  have hΓ:0<Γ:=Gamma_pos q L j
  have hA:0<A:=BootstrapDonorCost.coefficient_pos C r
  have hM:0≤M:=by dsimp only [M];positivity [h_pos L]
  have hB:0≤Bcost:=mul_nonneg hA.le (add_nonneg (sq_nonneg _) (mul_nonneg hΓ.le ht.1))
  have hT:=hg.2.2.choose_spec.2.1.1.2
  have hr:=hg.2.1.1.1
  have hm:=hg.2.1.1.2.1.le
  have hdy:=BootstrapDonorImpulse.dynamics h hg.1 b hj
  have hgr:=from_zero ⟨ht.1,ht.2.trans hT⟩ hdy.1 (hzero b j hj) hM
    (mul_nonneg (mul_nonneg hM₂ hΓ.le) hB) (fun s hs=>by
      have hsH:s∈Ioo (0:ℝ) H:=⟨hs.1,hs.2.trans_le ht.2⟩
      have hclosed:=Ioo_subset_Icc_self hsH
      let c:=BootstrapAdjacentLine.mean h b j s
      let z:=reference h b s+(R L j:Plane)
      let rad:=C.δloc*R L j
      have hrad:0<rad:=mul_pos hr (R_pos L j)
      have hrows (n:ℕ) (i:Fin 4):=BootstrapArcMaterial.probability_at hg b hclosed n i
      have hcar (n:ℕ) (hn:n≤N) (i:Fin 4):=BootstrapChartMaterial.macro_carrier hg b hclosed hn i
      have hS:=HierarchyExteriorSpatialRegularity.spatially_smooth (n:=j) (q:=q) hL hr.le hm strength
        (fun n i=>μ n i s) (reference h b s) (fun n _ i=>memLp_one_iff_integrable.mp ((hrows n i).1 1)) hcar
      have hC₂ (x:Plane) (hx:x∈Metric.closedBall z rad):ContDiffAt ℝ 2 (F s) x:=by
        have hi:x∈Metric.ball z (2*C.δloc*R L j):=Metric.closedBall_subset_ball
          (by dsimp only [rad] at hrad ⊢;linarith only [hrad]) hx
        exact ((hS.1 x hi).contDiffAt (Metric.isOpen_ball.mem_nhds hi)).of_le
          (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
      have hrem:=(SourceGroupedImpulseRemainder.four_tag (convex_closedBall z rad) hC₂
        (hbound s hs) (fun i=>(hrows j i).1 ⊤) (fun i=>(hrows j i).2.1) (fun i=>(hrows j i).2.2.1)
        hrad.le (hcar j hj) Subset.rfl (BootstrapAdjacentLine.mean_mem hg b hj hclosed) Γ).2.2.2.2.2
      rw [abs_of_pos hΓ] at hrem
      have hder:=hdy.2.1 s ⟨hs.1,hsH.2.trans_le hT⟩
      have hjet:‖deriv I s-fderiv ℝ (F s) c (I s)‖≤M₂*Γ*groupedCost μ j s:=by
        rw [hder.deriv];exact hrem
      have hG:=(BootstrapDonorImpulse.rate hg hL hScale b hj hsH).2.1
      have hop:=(ContinuousLinearMap.le_opNorm (fderiv ℝ (F s) c) (I s)).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
      have hc:groupedCost μ j s≤Bcost:=(BootstrapDonorCost.all hg hU hδ hArc hcone b hj hclosed).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hΓ.le)) hA.le)
      exact ⟨hder.differentiableAt.hasDerivAt,(norm_le_norm_sub_add (deriv I s) (fderiv ℝ (F s) c (I s))).trans
        ((add_le_add (hjet.trans (mul_le_mul_of_nonneg_left hc (mul_nonneg hM₂ hΓ.le))) hop).trans_eq (add_comm _ _))⟩)
  have hsmall:Scales.h L^beta q≤1:=by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (L_pos_of_log_eight_le hL).le) (beta_pos hg.1).le
  have hm64:M≤64:=by dsimp only [M];linarith
  have he:Real.exp (M*t)≤Real.exp 64:=Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hm64 ht.1).trans (by linarith only [ht.2.trans hT]))
  exact hgr.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg (mul_nonneg hM₂ hΓ.le) hB) ht.1)).trans_eq
    (by dsimp only [Bcost,A];ring))

theorem growth (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hp:Prepared h P v ψ)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout)
    (hL:Real.log 8≤L) (hScale:Real.log 2≤3*alpha q*L) (b:Fin 2) (hj:j≤N) (ht:t∈Icc (0:ℝ) H)
    (hM₂:0≤M₂) (hbound:Bound h C b j t M₂) :
    let Γ:=Gamma q L j
    ‖impulse q L (canonicalTags h b) j t‖≤(BootstrapDonorCost.coefficient C r*Real.exp 64)*M₂*
      (Γ*(d q L j)^2*t+Γ^2*t^2) := by
  exact growth_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) hU hδ hArc hcone hL hScale b hj ht hM₂ hbound

end EulerLean.Patch.BootstrapImpulseMajorant
