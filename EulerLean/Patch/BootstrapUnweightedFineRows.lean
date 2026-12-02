import EulerLean.Patch.BootstrapUnweightedFinePrice

/-! The native unweighted fine auxiliary rows on pp. 56–57. The stable kernel damps
the inherited stable component. The neutral kernels keep the actual elapsed time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUnweightedFineRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapSectionTimes BootstrapChartMaterial SourceNormalizationJetsC1 ReceiverFineWeightedIntegral
open CurrentWeightedDifferenceIntegral BootstrapReceiverComponentCaps BootstrapWeightedTriangularForces ReceiverMaterialSupremum
open OriginalUnweightedFineFeedback (auxiliary deltaFine)
open BootstrapUnweightedFineGreen (source)
open private delta_uniform from EulerLean.Patch.OriginalUnweightedFineFeedback

def Pointwise {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeComparison.Constants) (h:Pair q L N hq)
    (Mr Ccol:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  let v:=BootstrapUnweightedReceiverCaps.values C h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let R:=source q L n S Mr v
  ∀s∈Icc (0:ℝ) S,|(d s).1.1|≤|(d 0).1.1|+s*R ∧
    |(d s).1.2.2|≤Real.exp (-(lambda/2)*s)*|(d 0).1.2.2|+R/(lambda/2) ∧
    |(d s).2.1|≤|(d 0).2.1|+s*(Ccol*shape v+R)

def Estimate {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants) (B:BootstrapRegimeComparison.Constants)
    (h:Pair q L N hq) (K:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  let v:=BootstrapUnweightedReceiverCaps.values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ 0
  let T:=1+S
  let e:=epsilon q L n+(eta q L n)^2
  let δ:=deltaFine K q L n S
  let Y:ℝ:=auxiliary v
  (v.action:ℝ)+v.stable≤|d.1.1|+|d.1.2.2|+K*e*T^5+δ*(C.hStar+Y+v.angle+v.impulse) ∧
    (v.angle:ℝ)≤|d.2.1|+K*T*(C.hStar+Y)+K*e*T^5+δ*(Y+v.angle+v.impulse)

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃D≥(1:ℝ),∃Mr≥(1:ℝ),∃Ccol≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
        Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T:=time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
        Estimate C B h D n Φ G te S ∧ Pointwise B h Mr Ccol n Φ G te S := by
  dsimp only
  intro q h3 C r hr hcs hK hu hδ ha hk
  obtain ⟨_,_,Mr,hMr,Ccol,hcol,rows⟩:=Proposition55.on_paths_ordered hκ hκmax h3 C r hr hcs hK hu hδ ha hk
  let D:=BootstrapUnweightedFinePrice.coefficient Mr Ccol
  have hm:0≤Mr:=zero_le_one.trans hMr
  have hp:0≤Ccol:=zero_le_one.trans hcol
  have hD:1≤D:=BootstrapUnweightedFinePrice.one_le hm hp
  refine ⟨D,hD,Mr,hMr,Ccol,hcol,?_⟩
  intro B hB hw hΛ
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  have hSched:=add_nonneg hCs hr.1.2.2.2.2.2.2.2.1.le
  filter_upwards [rows B hB hw hΛ,BootstrapChartClock.eventually_preentry_clock h3 C B hSched zero_lt_one,
    delta_uniform h3 hCs (zero_lt_one.trans_le hD) zero_lt_one 0,eventually_ge_atTop (Real.log 8)] with L rows clock small hL
  intro N n hq h H te S Φ G hg hz hn hd hS hend hc hats
  let μ:=canonicalTags h
  let Ω:=fun m=>(h.evolution m).vorticity
  let τ:=tau q L n
  let v:=BootstrapUnweightedReceiverCaps.values B h n Φ G te S
  let d:=actualDifference q L te n (tags h) Φ
  let dc:=actualDifference q L te n μ Φ
  let x:=positionRatio q L n
  let R:=source q L n S Mr v
  have hτ:0<τ:=tau_pos q L n
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have hearly:te/τ≤1:=(clock hg hn te he (fun z hh=>(Option.some.inj (hd.symm.trans hh)).le)).le
  have hNorm (s:ℝ):(time te (tau q L n) s-te)/tau q L n=s:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hat:=hats S ⟨hS,le_rfl⟩
  have hCont:ContinuousOn d (Icc 0 S):=by simpa only [hNorm] using hat.2.2.2.1
  have hSch:S≤B.Csched*(1+ell q L n):=by simpa only [hNorm] using hat.2.2.2.2.2.2.2.2.2.2.2.1
  have hsmall:deltaFine D q L n S≤1:=by simpa only [pow_zero,one_mul] using small n S hS hSch
  have price:=rows hg hz hn hd hS hend hc hats
  have hDiff:EqOn dc d (Icc (0:ℝ) S):=(BootstrapReceiverComponentCaps.physical hg hn he.1 hend hc Φ).2
  have hε:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hwidth:0≤ReferenceBox.width q L n:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hloss:0≤loss q L n S:=mul_nonneg (by linarith only [hS]) (add_nonneg hwidth (sq_nonneg _))
  have caps:=BootstrapUnweightedReceiverCaps.caps h3 hL hS hats
  have hv:0≤total v:=by dsimp only [total,shape];positivity
  have hs0:0≤shape v:=by dsimp only [shape];positivity
  have hevt:0≤BootstrapQuietOffsetGrowth.coefficient:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hR:0≤R:=by dsimp only [R,source,budget];positivity
  have hraw:=BootstrapUnweightedFineGreen.rows (v:=v) (Ccol:=Ccol) hS hm hε hloss Ω μ Φ price.2.1.2.2.1
    (fun s hs=>(price.2.2.1 s hs).2) (by
      intro s hs
      have hv':=Ioo_subset_Icc_self hs
      obtain ⟨hA,hU,hV,_,hX,_,hFull⟩:=caps.2 s hv'
      have hξ:‖x⁻¹ • (d s).2.2‖≤1:=by simpa only [hNorm] using (hats s hv').2.2.2.2.2.2.2.1
      have hXI:(v.impulse:ℝ)≤total v:=by dsimp only [total];linarith only [hs0,v.angle.coe_nonneg,v.coarse.coe_nonneg]
      have hforces:=at_time (v:=v) h3 hL he.1 hearly hv' hm hp zero_le_one le_rfl
        (price.2.2.2 s hs).2.2.1 (price.2.1.1 s hv')
      have heq:actualDifference q L te n (canonicalTags h) Φ s=actualDifference q L te n (tags h) Φ s:=hDiff hv'
      have forces:=hforces (by rw [heq];exact hξ) (by simpa only [one_mul,heq] using hX.trans hXI)
        (by simpa only [one_mul,heq] using hFull) (by simpa only [one_mul,heq] using hA)
        (by simpa only [one_mul,heq] using hU) (by simpa only [one_mul,heq] using hV)
      simpa only [one_mul] using forces)
  have hd0:dc 0=d 0:=hDiff ⟨le_rfl,hS⟩
  have raw:Pointwise B h Mr Ccol n Φ G te S:=by
    intro s hs
    have hh:=hraw s hs
    change |(dc s).1.1|≤|(dc 0).1.1|+s*R ∧ |(dc s).1.2.2|≤Real.exp (-(lambda/2)*s)*|(dc 0).1.2.2|+R/(lambda/2) ∧
      |(dc s).2.1|≤|(dc 0).2.1|+s*(Ccol*shape v+R) at hh
    rwa [hd0,hDiff hs] at hh
  have hi:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S):=(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  refine ⟨BootstrapUnweightedFinePrice.collect v hS hm hp hε hwidth caps.1 hsmall
    ((norm_le_iff hS hi hCont.fst.fst).mpr ?_) ((norm_le_iff hS hi hCont.fst.snd.snd).mpr ?_)
    ((norm_le_iff hS hi hCont.snd.fst).mpr ?_),raw⟩
  · intro s hs
    rw [BootstrapUnweightedReceiverCaps.weight_zero,one_mul,Real.norm_eq_abs]
    exact (raw s hs).1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hR))
  · intro s hs
    rw [BootstrapUnweightedReceiverCaps.weight_zero,one_mul,Real.norm_eq_abs]
    have hx:Real.exp (-(lambda/2)*s)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos lambda_pos).le) hs.1)
    exact (raw s hs).2.1.trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hx) le_rfl)
  · intro s hs
    rw [BootstrapUnweightedReceiverCaps.weight_zero,one_mul,Real.norm_eq_abs]
    exact (raw s hs).2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 (add_nonneg (mul_nonneg hp hs0) hR)))

end EulerLean.Patch.BootstrapUnweightedFineRows
