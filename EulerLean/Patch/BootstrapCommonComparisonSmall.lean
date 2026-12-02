import EulerLean.Patch.BootstrapCommonComparisonIntegral

/-! The polynomial cost of the actual comparison integral vanishes uniformly in the
cutoff on the common graph parameters selected before the scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCommonComparisonSmall
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapRegimeComparison
open SourceNormalizationJetsC1 BootstrapChartMaterial ReceiverMaterialSupremum

theorem eventually_small {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      ∀B:BootstrapRegimeComparison.Constants,B.admissible → C.cstar=1/8 → 16≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∀tol>0,∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
        Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
        ∀n<N,∀(Φ:Phases n) (G:Graphs n) (te S:ℝ),
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
        BootstrapComparisonIntegral.Bound B h n Φ G te S tol := by
  dsimp only
  intro q h3 C r hr B hB hcs hK hu hδ ha hk hw hΛ tol htol
  obtain ⟨D,hD,paid⟩:=BootstrapCommonComparisonIntegral.eventually_price hκ hκmax h3 C r hr B
    hB hcs hK hu hδ ha hk hw hΛ
  let F:=D*(1+B.Csched)^2
  have hD₀:0<D:=zero_lt_one.trans_le hD
  have hsched:0≤B.Csched:=hB.2.2.2.2.2.2.2.2.2.1.le
  have hF:0<F:=by dsimp only [F];positivity
  filter_upwards [paid,ReceiverComparisonMargins.comparison h3 (div_pos htol hF) 2,
    eventually_ge_atTop (Real.log 8)] with L cost margin hL
  intro N hq h H hg hzero n hn Φ G te S hit hS hend hc hats
  have hpre:=cost hg hzero n hn Φ G te S hit hS hend hc hats
  let ε:=epsilon q L n
  let v:=components q L B.κ B.Λ te S n (tags h) Φ G (rate h te n Φ)
  let E:=(errors ε v).1
  let V:=ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/ε
  have hε:0<ε:=epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hE:0≤E:=mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
  have hwidth:0≤ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hV:0≤V:=add_nonneg (add_nonneg hwidth (sq_nonneg _)) (div_nonneg (sq_nonneg _) hε.le)
  have hNorm:(time te (tau q L n) S-te)/tau q L n=S:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hSched:S≤B.Csched*(1+ell q L n):=by
    simpa only [hNorm] using (hats S ⟨hS,le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hpre.1,?_⟩
  intro u hu
  have hle:1+u≤(1+B.Csched)*(1+ell q L n):=by nlinarith only [hu.2,hSched,ell_nonneg h3 hL n]
  have hPay:D*BootstrapCommonComparisonIntegral.cost q L n u≤tol:=by
    calc
      _≤D*(((1+B.Csched)*(1+ell q L n))^2*V):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hu.1]) hle 2) hV) hD₀.le
      _=((1+ell q L n)^2*V)*F:=by dsimp only [F];ring
      _≤tol:=(le_div_iff₀ hF).mp (margin n)
  exact (hpre.2 u hu).trans (mul_le_mul_of_nonneg_right hPay (by change 0≤1+E;linarith only [hE]))

end EulerLean.Patch.BootstrapCommonComparisonSmall
