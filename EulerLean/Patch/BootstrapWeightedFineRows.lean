import EulerLean.Patch.BootstrapAuxiliaryGreen
import EulerLean.Patch.BootstrapChartClock

/-! The three true weighted Volterra estimates in the proof of (5.24), before
absorption or pricing the discrepancy inherited at the donor's outgoing event. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapWeightedFineRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapSectionTimes BootstrapChartMaterial SourceNormalizationJetsC1 ReceiverFineWeightedIntegral
open CurrentWeightedDifferenceIntegral BootstrapReceiverComponentCaps BootstrapWeightedTriangularForces
open ReceiverMaterialSupremum

def Estimate {q L:ℝ} {N:ℕ} {hq:1<q} (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (K:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  let v:=values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let w:=weight (nativeRate h n te)
  let e:=epsilon q L n+(eta q L n)^2
  let b:=loss q L n S*total v
  let A:=|(d 0).1.1|+K*(e+b)
  let V:=|(d 0).1.2.2|+K*(e+b)
  let P:=|(d 0).2.1|+K*(e+b+shape v)
  (v.action:ℝ)≤A ∧ (v.stable:ℝ)≤V ∧ (v.angle:ℝ)≤P ∧
    ∀s∈Icc (0:ℝ) S,w s*|(d s).1.1|≤A ∧ w s*|(d s).1.2.2|≤V ∧ w s*|(d s).2.1|≤P

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃D≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
        Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) → Estimate B h D n Φ G te S := by
  dsimp only
  intro q h3 C r hr hcs hK hu hδ ha hk
  obtain ⟨_,_,Mr,hMr,Ccol,hcol,rows⟩:=Proposition55.on_paths_ordered hκ hκmax h3 C r hr hcs hK hu hδ ha hk
  obtain ⟨D,hD,green⟩:=BootstrapAuxiliaryGreen.rows (zero_le_one.trans hMr) (zero_le_one.trans hcol)
  refine ⟨D,hD,?_⟩
  intro B hB hw hΛ
  have hSched:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hr.1.2.2.2.2.2.2.2.1.le
  filter_upwards [rows B hB hw hΛ,BootstrapChartClock.eventually_preentry_clock h3 C B hSched zero_lt_one,
    eventually_ge_atTop (Real.log 8)] with L rows clock hL
  intro N n hq h H te S Φ G hg hz hn hd hS hend hc hats
  let μ:=canonicalTags h
  let Ω:=fun m=>(h.evolution m).vorticity
  let τ:=tau q L n
  let a:=rate h te n Φ
  let v:=values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let dc:=actualDifference q L te n μ Φ
  let x:=positionRatio q L n
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hτ:0<τ:=tau_pos q L n
  have hpre:te/τ≤1:=(clock hg hn te he (fun z hhit=>(Option.some.inj (hd.symm.trans hhit)).le)).le
  have hNorm (s:ℝ):(time te (tau q L n) s-te)/tau q L n=s:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hat:=hats S ⟨hS,le_rfl⟩
  have hai:IntegrableOn a (Icc 0 S):=by simpa only [hNorm] using hat.2.2.1
  have hCont:ContinuousOn d (Icc 0 S):=by simpa only [hNorm] using hat.2.2.2.1
  have price:=rows hg hz hn hd hS hend hc hats
  obtain ⟨hRate,hDiff⟩:=BootstrapReceiverComponentCaps.physical hg hn he.1 hend hc Φ
  have floors (s:ℝ) (hs:s∈Icc (0:ℝ) S):lambda/2≤a s ∧ lambda/2≤ -stableCoefficient q L te n μ Φ s :=
    ⟨(price.2.2.1 s hs).1.trans_eq (hRate hs).symm,(price.2.2.1 s hs).2⟩
  have hε:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hwidth:0≤ReferenceBox.width q L n:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hloss:0≤loss q L n S:=mul_nonneg (by linarith only [hS]) (add_nonneg hwidth (sq_nonneg _))
  have hrow:=green (v:=v) (a:=a) hS hε hloss Ω μ Φ price.2.1.2.2.1 hai floors (by
    intro s hs
    have hv:=Ioo_subset_Icc_self hs
    have hstat:=BootstrapReceiverComponentCaps.bounds h3 hL hS hat s hv
    have hpoint:=price.2.2.2 s hs
    have hξ:‖x⁻¹ • (d s).2.2‖≤1:=by simpa only [hNorm] using (hats s hv).2.2.2.2.2.2.2.1
    have hm:weight a s≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hs.1.le (fun t ht=>(div_nonneg lambda_pos.le (by norm_num)).trans
        (floors t ⟨ht.1,ht.2.trans hs.2.le⟩).1)))
    apply at_time h3 hL he.1 hpre hv (zero_le_one.trans hMr) (zero_le_one.trans hcol) (Real.exp_pos _).le hm
      hpoint.2.2.1 (price.2.1.1 s hv)
    all_goals rw [hDiff hv]
    · exact hξ
    · exact hstat.2.2.2.2
    · exact hstat.2.2.2.1
    · exact hstat.1
    · exact hstat.2.1
    · exact hstat.2.2.1)
  have hd0:dc 0=d 0:=hDiff ⟨le_rfl,hS⟩
  let b:=loss q L n S*total v
  let e:=epsilon q L n+(eta q L n)^2
  have p (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      weight a s*|(d s).1.1|≤|(d 0).1.1|+D*(e+b) ∧
      weight a s*|(d s).1.2.2|≤|(d 0).1.2.2|+D*(e+b) ∧
      weight a s*|(d s).2.1|≤|(d 0).2.1|+D*(e+b+shape v):=by
    have hh:=hrow s hs
    change weight a s*|(dc s).1.1|≤|(dc 0).1.1|+D*(e+b) ∧
      weight a s*|(dc s).1.2.2|≤|(dc 0).1.2.2|+D*(e+b) ∧
      weight a s*|(dc s).2.1|≤|(dc 0).2.1|+D*(e+b+shape v) at hh
    rwa [hd0,show dc s=d s from hDiff hs] at hh
  refine ⟨(norm_le_iff hS hai hCont.fst.fst).mpr ?_,(norm_le_iff hS hai hCont.fst.snd.snd).mpr ?_,
    (norm_le_iff hS hai hCont.snd.fst).mpr ?_,?_⟩
  · intro s hs
    simpa only [Real.norm_eq_abs] using (p s hs).1
  · intro s hs
    simpa only [Real.norm_eq_abs] using (p s hs).2.1
  · intro s hs
    simpa only [Real.norm_eq_abs] using (p s hs).2.2
  · intro s hs
    have hW:weight (nativeRate h n te) s=weight a s:=by
      unfold weight
      congr 2
      apply intervalIntegral.integral_congr
      intro t ht
      have hv:t∈Icc (0:ℝ) s:=by simpa only [uIcc_of_le hs.1] using ht
      exact (hRate ⟨hv.1,hv.2.trans hs.2⟩).symm
    rw [hW]
    exact p s hs

end EulerLean.Patch.BootstrapWeightedFineRows
