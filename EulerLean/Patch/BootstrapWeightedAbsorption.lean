import EulerLean.Patch.BootstrapNeutralWeightedRows
import EulerLean.Patch.BootstrapWeightedFineRows
import EulerLean.Patch.BootstrapAuxiliaryScale
import EulerLean.Patch.ReceiverMaterialAuxiliaryAbsorption

/-! The complete auxiliary and angular supremum in (5.24). All four
neutral/stable prices and the order-one phase column use the same
actual paths. Their coefficient precedes the comparison guard heights. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapWeightedAbsorption
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapRegimeComparison
open SourceNormalizationJetsC1 BootstrapReceiverComponentCaps BootstrapCoupledPrice ReceiverMaterialSupremum
open BootstrapWeightedTriangularForces (loss)
open scoped Topology

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃M≥(1:ℝ),∀(B:BootstrapRegimeComparison.Constants),B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      let E:=errors (epsilon q L n) (values B h n Φ G te S)
      E.2.2≤M*(epsilon q L n+(eta q L n)^2)*(1+E.1) ∧ E.2.1≤M*(epsilon q L n+(eta q L n)^2)*(1+E.1) := by
  dsimp only
  intro q h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨Df,hDf,fine⟩:=BootstrapWeightedFineRows.eventually_on_prefix hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨Dn,hDn,neutral⟩:=BootstrapNeutralWeightedRows.eventually_on_prefix hκ hκmax h3 C r hr hcs hu hδ ha hk
  let Cf:=2*(1+Df)
  have hf:0≤Df:=zero_le_one.trans hDf
  have hn':0≤Dn:=zero_le_one.trans hDn
  have hCf:0≤Cf:=by dsimp only [Cf];positivity
  obtain ⟨d,hd,M,hM,solve⟩:=ReceiverMaterialAuxiliaryAbsorption.combine hCf hn' hn'
  refine ⟨M,hM,?_⟩
  intro B hB hw hΛ
  let gate:=d/(4*(1+Df+Dn))
  have hgate:0<gate:=div_pos hd (by positivity)
  have hgeq:gate*(4*(1+Df+Dn))=d:=div_mul_cancel₀ _ (by positivity)
  filter_upwards [fine B hB hw hΛ,neutral B hB hw hΛ,BootstrapStoredEntrance.eventually_small hκ hκmax
    h3 C r hr hu hδ ha hk B hB hcs hw hΛ 1 zero_lt_one,
    BootstrapAuxiliaryScale.eventually_small h3 hB.2.2.2.2.2.2.2.2.2.1.le hgate 1,
    eventually_gt_atTop (0:ℝ)] with L frow nrow entry scale hl
  intro N n hq h H te S Φ G hg hz hm hn hit hS hend hc hats
  let ε:=epsilon q L n
  let η:=eta q L n
  let e:=ε+η^2
  let v:=values B h n Φ G te S
  let F:=total v
  let b:=BootstrapAuxiliaryScale.base q L n
  have hε:0<ε:=epsilon_pos hl q n
  have he:0≤e:=add_nonneg hε.le (sq_nonneg η)
  have hF:0≤F:=by dsimp only [F,total,shape];positivity
  have hTot:ReceiverFineFeedbackPayment.total v=F:=by unfold ReceiverFineFeedbackPayment.total errors F total shape;ring
  have hs0:=hats 0 ⟨le_rfl,hS⟩
  simp only [time,mul_zero,add_zero] at hs0
  have hentry:=entry hg hz hm hn hit hs0.1 (hs0.2.1 te ⟨le_rfl,le_rfl⟩)
  rw [one_mul] at hentry
  have h0:=ReceiverFineFeedbackPayment.entry_components q L B.κ B.Λ te n (tags h) Φ G
  have hObs:(time te (tau q L n) S-te)/tau q L n=S:=by rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hsch:S≤B.Csched*(1+ell q L n):=by simpa only [hObs] using (hats S ⟨hS,le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hcost:(1+S)*b≤gate:=by simpa only [pow_one] using scale n S ⟨hS,hsch⟩
  obtain ⟨hb,hfb,hfine⟩:=BootstrapAuxiliaryScale.bounds q L n
  have hβ:feedback q L n≤gate:=hfb.trans ((le_mul_of_one_le_left hb (by linarith only [hS]:1≤1+S)).trans hcost)
  have hσ:loss q L n S≤2*gate:=by
    unfold loss
    apply (mul_le_mul_of_nonneg_left hfine (by linarith only [hS]:0≤2+S)).trans
    nlinarith only [hcost,mul_nonneg hS hb]
  have hfd:2*Df*loss q L n S≤d:=by
    nlinarith only [hgeq,mul_le_mul_of_nonneg_left hσ hf,hgate,mul_nonneg hgate.le hn']
  have hnd:Dn*feedback q L n≤d:=by
    nlinarith only [hgeq,mul_le_mul_of_nonneg_left hβ hn',hgate,mul_nonneg hgate.le hf,mul_nonneg hgate.le hn']
  obtain ⟨hA,hV,hP,_⟩:=frow hg hz hn hit hS hend hc hats
  obtain ⟨hX,hE⟩:=nrow hg hz hm hn hit hS hend hc hats
  have hA0:=h0.1.trans hentry
  have hV0:=h0.2.2.1.trans hentry
  have hP0:=h0.2.2.2.1.trans hentry
  have hfCost:=mul_le_mul_of_nonneg_right hfd hF
  have hnCost:=mul_le_mul_of_nonneg_right hnd hF
  have hb₀:0≤loss q L n S:=by
    unfold loss
    exact mul_nonneg (by linarith only [hS]) (add_nonneg (add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)) (sq_nonneg _))
  have hsrc:ε≤e:=le_add_of_nonneg_right (sq_nonneg _)
  have hshape:0≤shape v:=by unfold shape;positivity
  have hScl:(v.action:ℝ)+v.expanding+v.stable=shape v:=rfl
  apply solve v hε
  · rw [hTot]
    change (v.action:ℝ)+v.stable≤Cf*e+d*F
    change (v.action:ℝ)≤_+Df*(e+loss q L n S*F) at hA
    change (v.stable:ℝ)≤_+Df*(e+loss q L n S*F) at hV
    dsimp only [Cf]
    nlinarith only [hA,hV,hA0,hV0,hsrc,hfCost]
  · rw [hTot,hScl]
    change (v.angle:ℝ)≤Cf*(e+shape v)+d*F
    change (v.angle:ℝ)≤_+Df*(e+loss q L n S*F+shape v) at hP
    dsimp only [Cf]
    nlinarith only [hP,hP0,hsrc,hfCost,he,hshape,mul_nonneg hf he,mul_nonneg hf hshape,mul_nonneg hf (mul_nonneg hb₀ hF)]
  · rw [hTot]
    exact hX.trans (add_le_add le_rfl hnCost)
  · rw [hTot]
    exact hE.trans (add_le_add le_rfl hnCost)

end EulerLean.Patch.BootstrapWeightedAbsorption
