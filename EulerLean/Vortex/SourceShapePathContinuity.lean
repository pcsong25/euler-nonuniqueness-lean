import EulerLean.Vortex.ForwardChart
import EulerLean.Vortex.CenteredChart

/-!
# Continuity of actual source shape coordinates

Source (2.2),(2.4),(4.8), PDF pp.12,34. A continuous actual labeled
configuration and the genuine source-chart identity derive continuity
of A,U,V and the midpoint offset. The phase path is NOT assumed
continuous and is NOT changed: the first three chart coordinates are
the actual angle-free norm/pairing/square-root expressions. Both positive
denominators are derived from the original positive-root reconstruction.
No coordinate continuity, moment regularity or integrability is an input.
-/

noncomputable section
namespace EulerLean.Vortex.SourceShapePathContinuity
open Set FullChartSmooth

/-- The original chart identity produces the shape/offset C0 needed for integration. -/
theorem continuous_coordinates {X : Type*} [TopologicalSpace X] {S : Set X}
    (y : X → Fin 4 → Plane) (A U V θ : X → ℝ) (ξ : X → Plane)
    (hy : ContinuousOn y S)
    (hA : ∀ t∈S,|A t-1|≤1/16) (hU : ∀ t∈S,|U t|≤1/16)
    (hV : ∀ t∈S,|V t|≤1/16)
    (hchart : ∀ t∈S,CenteredChart.axesCLM (y t)=inverseTuple ((A t,U t,V t),(θ t,ξ t))) :
    ContinuousOn A S ∧ ContinuousOn U S ∧ ContinuousOn V S ∧ ContinuousOn ξ S := by
  let z:=fun t=>(CenteredChart.axesCLM (y t)).1.1
  let w:=fun t=>(CenteredChart.axesCLM (y t)).1.2
  have hc:=CenteredChart.axesCLM.continuous.comp_continuousOn hy
  have hz : ContinuousOn z S:=hc.fst.fst
  have hw : ContinuousOn w S:=hc.fst.snd
  have hcoord (t : X) (ht : t∈S) :
      Intrinsic.A (z t) (w t)=A t ∧ ActualSaddle.U (z t) (w t)=U t ∧
        ActualSaddle.V (z t) (w t)=V t := by
    have hbox : (A t,U t,V t)∈smallSaddleBox := by
      refine ⟨?_,?_,?_⟩ <;> constructor <;>
        linarith [(abs_le.mp (hA t ht)).1,(abs_le.mp (hA t ht)).2,
          (abs_le.mp (hU t ht)).1,(abs_le.mp (hU t ht)).2,
          (abs_le.mp (hV t ht)).1,(abs_le.mp (hV t ht)).2]
    have hh:=congrArg Prod.fst (ForwardChart.forward_inverseTuple (θ t)
      ((A t,U t,V t),(θ t,ξ t)) hbox (by simp only [sub_self,abs_zero];positivity))
    rw [←hchart t ht] at hh
    change (Intrinsic.A (z t) (w t),ActualSaddle.U (z t) (w t),ActualSaddle.V (z t) (w t))=
      (A t,U t,V t) at hh
    exact ⟨congrArg Prod.fst hh,congrArg (fun p=>p.2.1) hh,congrArg (fun p=>p.2.2) hh⟩
  have hAp (t : X) (ht : t∈S) : 0<Intrinsic.A (z t) (w t) := by
    rw [(hcoord t ht).1]
    linarith [(abs_le.mp (hA t ht)).1]
  have hRp (t : X) (ht : t∈S) : 0<Intrinsic.R (z t) (w t) := by
    change 0<Intrinsic.R (CenteredChart.axesCLM (y t)).1.1 (CenteredChart.axesCLM (y t)).1.2
    rw [hchart t ht]
    dsimp only [inverseTuple,Reconstruction.fromSaddle]
    have ha : 0<A t := by linarith [(abs_le.mp (hA t ht)).1]
    rw [Reconstruction.intrinsic_R _ _ _ _ ha (inverseRadius_pos _ _ ha)]
    exact inverseRadius_pos _ _ ha
  have hAc : ContinuousOn (fun t=>Intrinsic.A (z t) (w t)) S :=
    (Complex.continuous_normSq.comp_continuousOn hz).sub
      (Complex.continuous_normSq.comp_continuousOn hw)
  have hRc : ContinuousOn (fun t=>Intrinsic.R (z t) (w t)) S := by
    exact (hz.norm.const_mul 2).mul hw.norm
  have hBc : ContinuousOn (fun t=>Intrinsic.B (z t) (w t)) S := by
    exact ((Complex.continuous_re.comp_continuousOn
      (hz.mul (Complex.continuous_conj.comp_continuousOn hw)))).const_mul 2
  have hden:= (hAc.mul hRc).sqrt
  have hne (t : X) (ht : t∈S) : Real.sqrt (Intrinsic.A (z t) (w t)*Intrinsic.R (z t) (w t))≠0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (hAp t ht) (hRp t ht)))
  have hX : ContinuousOn (fun t=>ActualSaddle.X (z t) (w t)) S :=
    (hRc.sub hAc).div hden hne
  have hY : ContinuousOn (fun t=>ActualSaddle.Y (z t) (w t)) S :=
    hBc.neg.div hden hne
  refine ⟨hAc.congr (fun t ht=>(hcoord t ht).1.symm),
    (hX.sub hY).congr (fun t ht=>(hcoord t ht).2.1.symm),
    (hX.add hY).congr (fun t ht=>(hcoord t ht).2.2.symm),?_⟩
  exact hc.snd.congr (fun t ht=>congrArg Prod.snd (hchart t ht) |>.symm)

end EulerLean.Vortex.SourceShapePathContinuity
