import EulerLean.Patch.BootstrapQuietOffsetGrowth
import EulerLean.Patch.BootstrapChartClock
import EulerLean.Scales.ExteriorClockCosts

/-! The compact-stage signed-offset bound from physical zero up to any
point of the arc. The total finite event schedule tends to zero before
all cutoffs, so the fixed diameter of the matched arc is affordable. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCompactArcOffset
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartClock
open HierarchyQuietSelectedNeutralUpperC1 HierarchySourceCurrentWeightedDefectC1
open private integrate from EulerLean.Patch.BootstrapDonorImpulseGrowth
open private previous_hessian from EulerLean.Patch.BootstrapQuietOffsetGrowth
open scoped Topology

theorem eventually_on_arc {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout):
    ∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H t:ℝ},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → t∈Icc (0:ℝ) H →
      inStage q L N n H C.hStar C.Rout (tags h) 1 .arc t →
      ‖offset q L n (tags h 1) t‖≤C.Cχ*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q):=by
  let A:=max (52:ℝ) (12*r.Cstar^2+4)
  let K:=256*A*Real.exp 64
  have hA:0<A:=(by norm_num:(0:ℝ)<52).trans_le (le_max_left ..)
  have hK:0<K:=by dsimp only [K];positivity
  obtain ⟨_,_,_,_,_,_,_,hTp,_,_,_,_,_,hχ,_⟩:=hr.1
  have hCs:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hTp.le
  have limit:=(weighted_time_sum_tendsto h3).const_mul (B.Csched+C.Tplus)
  rw [mul_zero] at limit
  filter_upwards [eventually_scale_admissible h3,limit.eventually (gt_mem_nhds (div_pos hχ hK))] with L hl total
  intro N n hq h H t reg zero ht arc
  let dₙ:=d q L n
  let Γ:=Gamma q L n
  have hΓ:0<Γ:=Gamma_pos q L n
  have hD:0<dₙ:=d_pos q L n
  have hn:n≤N:=arc.2.1.le
  have cap:t≤cappedOutgoing C h H n:=by
    cases ho:outgoing q L N n H C.hStar C.Rout (tags h) with
    | none =>simpa only [cappedOutgoing,ho,Option.getD_none] using ht.2
    | some te =>simpa only [cappedOutgoing,ho,Option.getD_some] using arc.2.2.2 te ho
  have sum:OriginalSectionSchedule.duration q L n N≤∑'j:ℕ,tau q L j*(1+ell q L j):=
    (summable_weighted_time h3 hl.1 hl.2).sum_le_tsum (Finset.Ico n N)
      (fun j _=>mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg h3 hl.1 j)))
  have timeSmall:t*K<C.Cχ:=(lt_div_iff₀ hK).mp
    (((cap.trans (capped_outgoing_le reg hl.1 hn)).trans (mul_le_mul_of_nonneg_left sum hCs)).trans_lt total)
  have hi:=integrate reg zero hl.1 hl.2 1 hn ht (D:=A*dₙ^2) (mul_nonneg hA.le (sq_nonneg _))
    (fun s hs=>by
      have hsH:s∈Icc (0:ℝ) H:=⟨hs.1,hs.2.trans ht.2⟩
      obtain ⟨ts,hts,hit⟩:=arc.2.2.1
      by_cases hbefore:s≤ts
      · have ch:inStage q L N n H C.hStar C.Rout (tags h) 1 .chart s:=
          Or.inr ⟨arc.2.1,fun u hpu=>hbefore.trans (Option.some.inj (hit.symm.trans hpu)).le⟩
        exact (BootstrapDonorCost.chart reg hu hd ha hk 1 hn hsH ch).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
      · have ar:inStage q L N n H C.hStar C.Rout (tags h) 1 .arc s:=
          ⟨rfl,arc.2.1,⟨ts,le_of_not_ge hbefore,hit⟩,fun u hou=>hs.2.trans (arc.2.2.2 u hou)⟩
        exact (BootstrapDonorCost.arc reg ha hk hsH ar).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  have hc:=BootstrapQuietOffsetGrowth.offset_impulse reg 1 hn ht
  have e:=congrArg Prod.snd (BootstrapChartMaterial.canonical_axes h h3 1 n
    ⟨ht.1,ht.2.trans reg.2.2.choose_spec.2.1.1.2⟩)
  change offset q L n (canonicalTags h 1) t=offset q L n (tags h 1) t at e
  rw [←e,hc]
  have clock:=ExteriorClockCosts.hessian_clock_eq h3 L n
  let Rhs:=Scales.h L^beta q*R L n^(nu q-3)
  have hrhs:0<Rhs:=mul_pos (Real.rpow_pos_of_pos (h_pos L) _) (Real.rpow_pos_of_pos (R_pos L n) _)
  have hess:BootstrapDonorImpulse.hessian q L n≤256*Rhs:=by
    unfold BootstrapDonorImpulse.hessian
    dsimp only [Rhs]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (previous_hessian h3 (L_pos_of_log_eight_le hl.1).le n)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (h_pos L) _).le)
  have closed:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hess hΓ.le)
      (mul_nonneg hA.le (sq_nonneg dₙ))) ht.1) (Real.exp_pos 64).le
  change dₙ*Rhs=_ at clock
  rw [mul_assoc C.Cχ,←clock]
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hΓ) hD)).mpr
  refine (hi.trans closed).trans ?_
  calc
    256*Rhs*Γ*(A*dₙ^2)*t*Real.exp 64=(t*K)*(Γ*dₙ^2*Rhs):=by dsimp only [K];ring
    _≤(2*C.Cχ)*(Γ*dₙ^2*Rhs):=mul_le_mul_of_nonneg_right (by linarith only [timeSmall,hχ])
      (mul_nonneg (mul_nonneg hΓ.le (sq_nonneg dₙ)) hrhs.le)
    _=_:=by ring

end EulerLean.Patch.BootstrapCompactArcOffset
