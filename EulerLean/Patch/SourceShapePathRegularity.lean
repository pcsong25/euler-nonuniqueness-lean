import EulerLean.Vortex.SourceShapePathContinuity
import EulerLean.Foundation.LocalACScalarComposition
import EulerLean.Patch.TransportMoment

/-!
# Genuine angle-free source coordinate regularity

Source (2.4),(4.7), PDF pp.12,33. The actual A/U/V expressions are the
first three components of EVERY fixed-anchor forward chart. Their local
C1 regularity holds on the OPEN UNION of all chart domains. A genuine
whole source-chart identity places the SAME AC axes curve in that union,
without continuity of its supplied phase or a phase rechoice. Actual AC
composition then gives the original coordinate paths' absolute continuity.
-/

noncomputable section
namespace EulerLean.Patch.SourceShapePathRegularity
open Set Vortex FullChartSmooth
open scoped Topology

/-- The three actual angle-free coordinates of the SAME reconstructed state. -/
theorem coordinates_eq (p : Parameters) (hp : p.1 ∈ smallSaddleBox)
    {q : AxesOffset} (hq : q=inverseTuple p) :
    Intrinsic.A q.1.1 q.1.2=p.1.1 ∧ ActualSaddle.U q.1.1 q.1.2=p.1.2.1 ∧
      ActualSaddle.V q.1.1 q.1.2=p.1.2.2 := by
  have hh:=congrArg Prod.fst (ForwardChart.forward_inverseTuple p.2.1 p hp
    (by simp only [sub_self,abs_zero];positivity))
  rw [←hq] at hh
  change (Intrinsic.A q.1.1 q.1.2,ActualSaddle.U q.1.1 q.1.2,ActualSaddle.V q.1.1 q.1.2)=p.1 at hh
  exact ⟨congrArg Prod.fst hh,congrArg (fun z=>z.2.1) hh,congrArg (fun z=>z.2.2) hh⟩

/-- The actual half-axes/offset inherit AC from the four original component paths. -/
theorem axes_ac {a b : ℝ} {y : ℝ → Fin 4 → Plane}
    (hy : ∀ j, AbsolutelyContinuousOnInterval (fun t=>y t j) a b) :
    AbsolutelyContinuousOnInterval (fun t=>CenteredChart.axesCLM (y t)) a b := by
  have hz:=((hy 0).sub (hy 1)).const_smul ((2:ℝ)⁻¹)
  have hw:=((hy 2).sub (hy 3)).const_smul ((2:ℝ)⁻¹)
  have hξ:=(((hy 0).add (hy 1)).sub ((hy 2).add (hy 3))).const_smul ((2:ℝ)⁻¹)
  have hh:=Euler.absolutelyContinuousOnInterval_prodMk
    (Euler.absolutelyContinuousOnInterval_prodMk hz hw) hξ
  convert! hh using 1
  funext t
  change (((y t 0-y t 1)/(2:Plane),(y t 2-y t 3)/(2:Plane)),
    (y t 0+y t 1-y t 2-y t 3)/(2:Plane))=
    (((2:ℝ)⁻¹ • (y t 0-y t 1),(2:ℝ)⁻¹ • (y t 2-y t 3)),
      (2:ℝ)⁻¹ • ((y t 0+y t 1)-(y t 2+y t 3)))
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ext <;> simp only [div_eq_mul_inv] <;> ring

/-- Genuine AC of the axes and the original source chart derive A/U/V AC. -/
theorem coordinates_ac {a b : ℝ} {γ : ℝ → AxesOffset}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (A U V θ : ℝ → ℝ) (ξ : ℝ → Plane)
    (hA : ∀ t∈uIcc a b,|A t-1|≤1/16)
    (hU : ∀ t∈uIcc a b,|U t|≤1/16) (hV : ∀ t∈uIcc a b,|V t|≤1/16)
    (hchart : ∀ t∈uIcc a b,γ t=inverseTuple ((A t,U t,V t),(θ t,ξ t))) :
    AbsolutelyContinuousOnInterval A a b ∧ AbsolutelyContinuousOnInterval U a b ∧
      AbsolutelyContinuousOnInterval V a b := by
  let O : Set AxesOffset:=⋃ θ₀:ℝ,ForwardChart.domain θ₀
  have hO : IsOpen O:=isOpen_iUnion (fun θ₀=>ForwardChart.isOpen_domain θ₀)
  have hbox (t : ℝ) (ht:t∈uIcc a b) : (A t,U t,V t)∈smallSaddleBox:=by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp (hA t ht)).1,(abs_le.mp (hA t ht)).2,
        (abs_le.mp (hU t ht)).1,(abs_le.mp (hU t ht)).2,
        (abs_le.mp (hV t ht)).1,(abs_le.mp (hV t ht)).2]
  have hcoord (t : ℝ) (ht:t∈uIcc a b):=
    coordinates_eq ((A t,U t,V t),(θ t,ξ t)) (hbox t ht) (hchart t ht)
  have hRange : MapsTo γ (uIcc a b) O:=by
    intro t ht
    apply mem_iUnion.mpr
    refine ⟨θ t,?_⟩
    rw [hchart t ht]
    exact LocalChart.physical_subset_forwardDomain (θ t)
      (LocalChart.inverseTuple_mem_physicalDomain (θ t) ((A t,U t,V t),(θ t,ξ t))
        (LocalChart.source_box_mem_parameterDomain (θ t) _ (hbox t ht)
          (by simp only [sub_self,abs_zero];positivity)))
  have hSA : ContDiffOn ℝ 1 (fun q:AxesOffset=>Intrinsic.A q.1.1 q.1.2) O:=by
    intro q hq
    obtain ⟨θ₀,hθ⟩:=mem_iUnion.mp hq
    have hh:=(ForwardChart.contDiffAt_forward θ₀ q hθ).fst.fst
    simpa only [ForwardChart.forward] using (hh.of_le (by simp)).contDiffWithinAt
  have hSU : ContDiffOn ℝ 1 (fun q:AxesOffset=>ActualSaddle.U q.1.1 q.1.2) O:=by
    intro q hq
    obtain ⟨θ₀,hθ⟩:=mem_iUnion.mp hq
    have hh:=(ForwardChart.contDiffAt_forward θ₀ q hθ).fst.snd.fst
    simpa only [ForwardChart.forward] using (hh.of_le (by simp)).contDiffWithinAt
  have hSV : ContDiffOn ℝ 1 (fun q:AxesOffset=>ActualSaddle.V q.1.1 q.1.2) O:=by
    intro q hq
    obtain ⟨θ₀,hθ⟩:=mem_iUnion.mp hq
    have hh:=(ForwardChart.contDiffAt_forward θ₀ q hθ).fst.snd.snd
    simpa only [ForwardChart.forward] using (hh.of_le (by simp)).contDiffWithinAt
  have hAA:=LocalACScalarComposition.comp_contDiffOn hγ hO hSA hRange
  have hUA:=LocalACScalarComposition.comp_contDiffOn hγ hO hSU hRange
  have hVA:=LocalACScalarComposition.comp_contDiffOn hγ hO hSV hRange
  refine ⟨?_,?_,?_⟩
  · exact EulerLean.Patch.TransportMoment.absolutelyContinuousOnInterval_congr hAA
      (fun t ht=>(hcoord t ht).1)
  · exact EulerLean.Patch.TransportMoment.absolutelyContinuousOnInterval_congr hUA
      (fun t ht=>(hcoord t ht).2.1)
  · exact EulerLean.Patch.TransportMoment.absolutelyContinuousOnInterval_congr hVA
      (fun t ht=>(hcoord t ht).2.2)

end EulerLean.Patch.SourceShapePathRegularity
