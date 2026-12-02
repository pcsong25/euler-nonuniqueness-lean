import EulerLean.Patch.BootstrapUnweightedFineRows
import EulerLean.Patch.BootstrapNeutralUnitRows
import EulerLean.Patch.BootstrapJointUnitMaximum
import EulerLean.Patch.BootstrapUnitTriangularAbsorption

/-! The sharp unweighted impulse bound on pp. 55–57. The same retained
phase, graphs and physical comparison enter all three rows, with the
original joint maximum of action, stable and coarser discrepancies. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapSharpImpulse
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapRegimeComparison
open SourceNormalizationJetsC1 BootstrapUnweightedReceiverCaps OriginalUnweightedFineFeedback
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral
open scoped Topology

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃M≥(1:ℝ),∀(B:BootstrapRegimeComparison.Constants),B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀Cevt≥(1:ℝ),∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let t:=time te (tau q L n) S
      t≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      let v:=values B h n Φ G te S
      let X:=ReceiverImpulseWeightedIntegral.actualImpulse q L te n (tags h) Φ
      let T:=1+S
      let J:=M*((epsilon q L n+(eta q L n)^2)*T^5+(Cevt*(positionRatio q L n)^2)*T^4*C.hStar)
      (v.impulse:ℝ)≤J ∧ J≤tol ∧ ∀s∈Icc (0:ℝ) S,‖X s‖≤J := by
  dsimp only
  intro q h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨Df,hDf,_,_,_,_,fine⟩:=BootstrapUnweightedFineRows.eventually_on_prefix hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨Dn,hDn,neutral⟩:=BootstrapNeutralUnitRows.eventually_on_prefix hκ hκmax h3 C r hr hcs hu hδ ha hk
  let Cb:=2+Df+Dn
  let M:=16*(4*Cb)^2
  have hf:0≤Df:=zero_le_one.trans hDf
  have hn':0≤Dn:=zero_le_one.trans hDn
  have hCb:1≤Cb:=by dsimp only [Cb];linarith only [hDf,hDn]
  have hM:1≤M:=by dsimp only [M];nlinarith only [hCb,sq_nonneg (Cb-1)]
  refine ⟨M,hM,?_⟩
  intro B hB hw hΛ Cevt hEvt tol htol
  let Kδ:=3*(Df+2*Dn)
  let gate:=1/(4*Kδ*(2+4*Cb))
  have hKδ:0<Kδ:=by dsimp only [Kδ];linarith only [hDf,hDn]
  have hgate:0<gate:=one_div_pos.mpr (by positivity)
  have hh:=hr.1.2.2.1.le
  have hCs:=hB.2.2.2.2.2.2.2.2.2.1.le
  filter_upwards [fine B hB hw hΛ,neutral B hB hw hΛ,BootstrapStoredEntrance.eventually_small hκ hκmax
    h3 C r hr hu hδ ha hk B hB hcs hw hΛ 1 zero_lt_one,
    BootstrapAuxiliaryScale.eventually_small h3 hCs hgate 3,
    OriginalUnweightedReceiverAbsorption.uniform_source h3 hCs (zero_le_one.trans hEvt) hCb hh htol,
    eventually_ge_atTop (Real.log 8)] with L frow nrow entry scale price hl
  intro N n hq h H te S Φ G hg hz hm hn hit hS hend hc hats
  let T:=1+S
  let p:=positionRatio q L n
  let e:=epsilon q L n+(eta q L n)^2
  let V:=Cevt*p^2
  let v:=values B h n Φ G te S
  let Y:=sourceY q L B.κ B.Λ te S n (tags h) Φ G
  let d:=actualDifference q L te n (tags h) Φ 0
  let b:=BootstrapAuxiliaryScale.base q L n
  let df:=deltaFine Df q L n S
  let dc:=Dn*T*b
  have hT:1≤T:=by dsimp only [T];linarith only [hS]
  have ht:=zero_le_one.trans hT
  have hε:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hl) q n).le
  have he:0≤e:=add_nonneg hε (sq_nonneg _)
  have hEt:epsilon q L n≤e*T^5:=(le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_right he (one_le_pow₀ hT))
  have hEt0:0≤e*T^5:=mul_nonneg he (pow_nonneg ht 5)
  obtain ⟨hb,_,hwid⟩:=BootstrapAuxiliaryScale.bounds q L n
  have hwidth:0≤ReferenceBox.width q L n:=add_nonneg
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hdf:0≤df:=mul_nonneg (mul_nonneg hf (sq_nonneg T)) (add_nonneg hwidth (sq_nonneg _))
  have hdc:0≤dc:=mul_nonneg (mul_nonneg hn' ht) hb
  have hV:0≤V:=mul_nonneg (zero_le_one.trans hEvt) (sq_nonneg _)
  have hY:=Y.coe_nonneg
  have hs0:=hats 0 ⟨le_rfl,hS⟩
  simp only [time,mul_zero,add_zero] at hs0
  have hentry:=entry hg hz hm hn hit hs0.1 (hs0.2.1 te ⟨le_rfl,le_rfl⟩)
  rw [one_mul] at hentry
  have h0:=ReceiverFineFeedbackPayment.entry_components q L B.κ B.Λ te n (tags h) Φ G
  have hA0:|d.1.1|≤e*T^5:=(h0.1.trans hentry).trans hEt
  have hV0:|d.1.2.2|≤e*T^5:=(h0.2.2.1.trans hentry).trans hEt
  have hP0:|d.2.1|≤e*T^5:=(h0.2.2.2.1.trans hentry).trans hEt
  have hObs:(time te (tau q L n) S-te)/tau q L n=S:=by rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hsch:S≤B.Csched*(1+ell q L n):=by simpa only [hObs] using (hats S ⟨hS,le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hBT,hPrice⟩:=price n S hS hsch
  have hbase:T^3*b≤gate:=scale n S ⟨hS,hsch⟩
  have hdf' : df≤Df*(T^2*b):=by
    change Df*T^2*(ReferenceBox.width q L n+p^2)≤_
    exact (mul_le_mul_of_nonneg_left hwid (mul_nonneg hf (sq_nonneg T))).trans_eq (by ring)
  have hdc' : dc≤Dn*(T^2*b):=by
    have ht2:T≤T^2:=by nlinarith only [hT,sq_nonneg (T-1)]
    have h:=mul_le_mul_of_nonneg_left ht2 (mul_nonneg hn' hb)
    dsimp only [dc];nlinarith only [h]
  have hdJoint:3*(df+dc+dc)≤Kδ*(T^2*b):=by dsimp only [Kδ];linarith only [hdf',hdc']
  have hFactor:2+4*Cb*T≤(2+4*Cb)*T:=by linarith only [hT]
  have hscale:3*(df+dc+dc)*(2+4*Cb*T)≤1/4:=by
    have hx:=mul_le_mul hdJoint hFactor (by positivity :0≤2+4*Cb*T) (by positivity:0≤Kδ*(T^2*b))
    have hpay:=mul_le_mul_of_nonneg_left hbase (show 0≤Kδ*(2+4*Cb) by positivity)
    have heq:Kδ*(2+4*Cb)*gate=1/4:=by dsimp only [gate];field_simp
    nlinarith only [hx,hpay,heq]
  obtain ⟨_,hlo,hhi⟩:=BootstrapJointUnitMaximum.attained_on_prefix h3 hl hS hats
  obtain ⟨ha₁,hp₁⟩:=(frow hg hz hn hit hS hend hc hats).1
  obtain ⟨hc₁,hx₁⟩:=nrow hg hz hm hn hit hS hend hc hats
  let Z:=C.hStar+(auxiliary v:ℝ)+v.angle
  have hz₀:0≤Z:=add_nonneg (add_nonneg hh (auxiliary v).coe_nonneg) v.angle.coe_nonneg
  have hdFE:Df+2≤Cb:=by dsimp only [Cb];linarith only [hn']
  have hdPE:Df+1≤Cb:=by dsimp only [Cb];linarith only [hn']
  have hdF:Df≤Cb:=by linarith only [hdFE]
  have hdN:Dn≤Cb:=by dsimp only [Cb];linarith only [hf]
  have hBudget:p^2≤V:=le_mul_of_one_le_left (sq_nonneg p) hEvt
  have hFA:(v.action:ℝ)+v.stable≤Cb*e*T^5+df*(Z+v.impulse):=by
    change (v.action:ℝ)+v.stable≤|d.1.1|+|d.1.2.2|+Df*e*T^5+df*(Z+v.impulse) at ha₁
    nlinarith only [ha₁,hA0,hV0,mul_le_mul_of_nonneg_right hdFE hEt0]
  have hP:(v.angle:ℝ)≤Cb*T*(C.hStar+(auxiliary v:ℝ))+Cb*e*T^5+df*((auxiliary v:ℝ)+v.angle+v.impulse):=by
    change (v.angle:ℝ)≤|d.2.1|+Df*T*(C.hStar+(auxiliary v:ℝ))+Df*e*T^5+df*((auxiliary v:ℝ)+v.angle+v.impulse) at hp₁
    nlinarith only [hp₁,hP0,mul_le_mul_of_nonneg_right hdPE hEt0,
      mul_le_mul_of_nonneg_right hdF (mul_nonneg ht (add_nonneg hh (auxiliary v).coe_nonneg))]
  have hE:(v.coarse:ℝ)≤Cb*e*T^5+dc*(Z+v.impulse):=by
    change (v.coarse:ℝ)≤Dn*e*T^5+dc*(Z+v.impulse) at hc₁
    nlinarith only [hc₁,mul_le_mul_of_nonneg_right hdN hEt0]
  have hX:(v.impulse:ℝ)≤Cb*e*T^5+Cb*V*T*Z+dc*v.impulse:=by
    change (v.impulse:ℝ)≤Dn*e*T^5+Dn*p^2*T*Z+dc*v.impulse at hx₁
    have hcoeff:=mul_le_mul hdN hBudget (sq_nonneg p) (zero_le_one.trans hCb)
    nlinarith only [hx₁,mul_le_mul_of_nonneg_right hdN hEt0,mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht hz₀)]
  have solved:=(BootstrapUnitTriangularAbsorption.from_rows v hCb hT he hV hdf hdc hdc hh hY hlo hhi hFA hE hP hX hscale hBT).2.2.2
  refine ⟨solved,hPrice,?_⟩
  intro s hs
  exact ((caps h3 hl hS hats).2 s hs).2.2.2.2.1.trans solved

end EulerLean.Patch.BootstrapSharpImpulse
