import EulerLean.Patch.BootstrapUniformCoupledComparison
import EulerLean.Foundation.InteriorRightSlopeIntegral

/-! Closed-time integration of the two actual (5.10) rows. A finite
coarser maximum can switch labels or vanish. The original time in both
quartic sources and the position factors in the fine impulse are retained. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoupledIntegralRows
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair
open BootstrapRegimeComparison BootstrapCoarserEnvelope SourceNormalizationJetsC1
open ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology

def impulsePrice {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : ℝ :=
  let p:=positionRatio q L n
  let τ:=tau q L n
  let t:=time te τ s
  let X:=actualImpulse q L te n (tags h) Φ
  let D:=actualDifference q L te n (tags h) Φ
  let E:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
  (τ*Scales.h L^beta q)*‖X s‖+p^2*(BootstrapImpulsePrice.fineMaximum p (D s)+E)+
      epsilon q L n*(1+t/τ)^4+p^2*(eta q L n)^2

theorem on_prefix {q L te S M:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n}
    (hS:0≤S) (hat:At C B h n Φ G te (time te (tau q L n) S))
    (hco:∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M)
    (hxi:BootstrapFineImpulseInequality.Bound h B n Φ G te S M) :
    let t:=time te (tau q L n)
    let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
    let X:=actualImpulse q L te n (tags h) Φ
    let Fc:=fun s=>M*BootstrapCoarserMaximumTransfer.price h B n Φ G te s
    let Fx:=fun s=>M*impulsePrice h B n Φ G te s
    ContinuousOn E (Icc 0 S) ∧ ContinuousOn X (Icc 0 S) ∧
      ContinuousOn Fc (Icc 0 S) ∧ ContinuousOn Fx (Icc 0 S) ∧
      ∀v∈Icc (0:ℝ) S,E v≤E 0+∫s in 0..v,Fc s ∧ ‖X v‖≤‖X 0‖+∫s in 0..v,Fx s := by
  let τ:=tau q L n
  let t:=time te τ
  let p:=positionRatio q L n
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
  let X:=actualImpulse q L te n (tags h) Φ
  let D:=actualDifference q L te n (tags h) Φ
  let F:=fun s=>BootstrapImpulsePrice.fineMaximum p (D s)
  have hObs:(time te (tau q L n) S-te)/tau q L n=S:=by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (tau_pos q L n).ne']
  have hD:ContinuousOn D (Icc 0 S):=by simpa only [hObs] using hat.2.2.2.1
  have hE:ContinuousOn E (Icc 0 S):=by simpa only [hObs] using hat.2.2.2.2.1
  have hX:ContinuousOn X (Icc 0 S):=(continuousOn_const (c:=p⁻¹)).smul hD.snd.snd
  have hF:ContinuousOn F (Icc 0 S):=hD.fst.norm.sup (hD.snd.fst.abs.sup hX.norm)
  have env:ContinuousOn (fun s=>epsilon q L n*(1+t s/τ)^4) (Icc (0:ℝ) S):=by dsimp only [t,time];fun_prop
  have hFc:ContinuousOn (fun s=>M*BootstrapCoarserMaximumTransfer.price h B n Φ G te s) (Icc 0 S):=by
    change ContinuousOn (fun s=>M*(((outerRatio q L n+τ*Scales.h L^beta q)*E s+p^3*F s+
        p^2*‖X s‖)+epsilon q L n*(1+t s/τ)^4+(eta q L n)^2)) _
    exact continuousOn_const.mul (((((continuousOn_const.mul hE).add (continuousOn_const.mul hF)).add
      (continuousOn_const.mul hX.norm)).add env).add continuousOn_const)
  have hFx:ContinuousOn (fun s=>M*impulsePrice h B n Φ G te s) (Icc 0 S):=by
    change ContinuousOn (fun s=>M*(((τ*Scales.h L^beta q)*‖X s‖+p^2*(F s+E s))+
      epsilon q L n*(1+t s/τ)^4+p^2*(eta q L n)^2)) _
    exact continuousOn_const.mul ((((continuousOn_const.mul hX.norm).add (continuousOn_const.mul
      (hF.add hE))).add env).add continuousOn_const)
  refine ⟨hE,hX,hFc,hFx,fun v hv=>⟨InteriorRightSlopeIntegral.bound hS hE hFc hco v hv,?_⟩⟩
  exact InteriorRightSlopeIntegral.bound hS hX.norm hFx (fun s hs _ e=>
    InteriorRightSlopeIntegral.norm_slope (hxi s hs).1 (hxi s hs).2 e) v hv

end EulerLean.Patch.BootstrapCoupledIntegralRows
