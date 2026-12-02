import EulerLean.Patch.BootstrapWeightedAbsorption
import EulerLean.Patch.BootstrapSharpImpulse

/-! Proposition 5.6, (5.24) and the small unweighted impulse. Both
auxiliary thresholds are chosen before every comparison guard height.
The pointwise weighted sum and the unit-weight impulse use the very
same two material charts, physical entry and closed prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStrictAuxiliaryGuards
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapRegimeComparison
open SourceNormalizationJetsC1 ReceiverMaterialSupremum BootstrapReceiverComponentCaps
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral ReceiverImpulseWeightedIntegral
open CurrentWeightedDifferenceIntegral
open scoped Topology

def Bounds {q L:ℝ} {N:ℕ} {hq:1<q} (C:BootstrapRegimeGeometry.Constants)
    (B:BootstrapRegimeComparison.Constants) (h:Pair q L N hq) (A M Cevt tol:ℝ)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  let ε:=epsilon q L n
  let e:=ε+(eta q L n)^2
  let v:=values B h n Φ G te S
  let E:=errors ε v
  let cost:=e*(1+E.1)
  let d:=actualDifference q L te n (tags h) Φ
  let X:=actualImpulse q L te n (tags h) Φ
  let E₀:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  let w:=weight (rate h te n Φ)
  let J:=M*(e*(1+S)^5+(Cevt*(positionRatio q L n)^2)*(1+S)^4*C.hStar)
  E.2.2<A*cost ∧ E.2.1<A*cost ∧
    (∀s∈Icc (0:ℝ) S,w s*(|(d s).1.2.2|+|(d s).1.1|+|(d s).2.1|+‖X s‖+E₀ s)≤A*cost) ∧
    ((BootstrapUnweightedReceiverCaps.values B h n Φ G te S).impulse:ℝ)≤J ∧ J≤tol ∧
    (∀s∈Icc (0:ℝ) S,‖X s‖≤J) ∧
    (A≤B.CE → E.2.2<B.CE*cost) ∧ (A≤B.Cθ → E.2.1<B.Cθ*cost)

theorem eventually_on_prefix {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃A≥(1:ℝ),∃M≥(1:ℝ),∀(B:BootstrapRegimeComparison.Constants),B.admissible → B.κ=κ → B.Λ=K.Λ →
      ∀Cevt≥(1:ℝ),∀tol>0,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let t:=time te (tau q L n) S
      t≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart t →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      Bounds C B h A M Cevt tol n Φ G te S := by
  dsimp only
  intro q h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨D,hD,weighted⟩:=BootstrapWeightedAbsorption.eventually_on_prefix hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  obtain ⟨M,hM,sharp⟩:=BootstrapSharpImpulse.eventually_on_prefix hκ hκmax h3 C r hr hcs hOut hu hδ ha hk
  let A:=2*D+1
  have hA:1≤A:=by dsimp only [A];linarith only [hD]
  refine ⟨A,hA,M,hM,?_⟩
  intro B hB hw hΛ Cevt hEvt tol htol
  filter_upwards [weighted B hB hw hΛ,sharp B hB hw hΛ Cevt hEvt tol htol,eventually_gt_atTop (0:ℝ)] with L paid unit hl
  intro N n hq h H te S Φ G hg hz hm hn hit hS hend hc hats
  let ε:=epsilon q L n
  let e:=ε+(eta q L n)^2
  let v:=values B h n Φ G te S
  let E:=errors ε v
  let cost:=e*(1+E.1)
  have hε:0<ε:=epsilon_pos hl q n
  have he:0<e:=add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hEU:0≤E.1:=mul_nonneg (inv_nonneg.mpr hε.le) v.expanding.coe_nonneg
  have hcost:0<cost:=mul_pos he (by linarith only [hEU])
  have hweak (z:ℝ) (hz:z≤D*e*(1+E.1)):z<A*cost:=by
    apply hz.trans_lt
    change D*e*(1+E.1)<A*(e*(1+E.1))
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_right (by dsimp only [A];linarith only [hD]) hcost
  obtain ⟨hAux,hAngle⟩:=paid hg hz hm hn hit hS hend hc hats
  obtain ⟨hX,hPaid,hPoint⟩:=unit hg hz hm hn hit hS hend hc hats
  have a:=hweak E.2.2 hAux
  have p:=hweak E.2.1 hAngle
  refine ⟨a,p,?_,hX,hPaid,hPoint,fun hA=>a.trans_le (mul_le_mul_of_nonneg_right hA hcost.le),
    fun hA=>p.trans_le (mul_le_mul_of_nonneg_right hA hcost.le)⟩
  intro s hs
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅⟩:=six hS (hats S ⟨hS,le_rfl⟩) s hs
  have hx:=add_le_add (add_le_add (add_le_add (add_le_add h₂ h₁) h₃) h₄) h₅
  let w:=weight (rate h te n Φ) s
  let d:=actualDifference q L te n (tags h) Φ s
  let x:=actualImpulse q L te n (tags h) Φ s
  let c:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (time te (tau q L n) s)
  have summed:w*(|d.1.2.2|+|d.1.1|+|d.2.1|+‖x‖+c)≤E.2.2+E.2.1:=by
    change w*|d.1.2.2|+w*|d.1.1|+w*|d.2.1|+w*‖x‖+w*c≤(v.stable:ℝ)+v.action+v.angle+v.impulse+v.coarse at hx
    change _≤(v.stable:ℝ)+v.action+v.impulse+v.coarse+v.angle
    linarith only [hx]
  apply summed.trans
  change E.2.2≤D*e*(1+E.1) at hAux
  change E.2.1≤D*e*(1+E.1) at hAngle
  change E.2.2+E.2.1≤A*cost
  dsimp only [A,cost] at *
  nlinarith only [hAux,hAngle,hcost]

end EulerLean.Patch.BootstrapStrictAuxiliaryGuards
