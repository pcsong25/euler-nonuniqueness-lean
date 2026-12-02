import EulerLean.Patch.CanonicalQuietStopMonitorsC1
import EulerLean.Vortex.SourceQuietChartClosure

/-!
# Literal quiet coordinate paths from genuine source-chart witnesses

Source pp.12,33--35,68--69. The global A/U/stable-V/offset observations
are fixed by the actual axes. Genuine saturated source-box membership
identifies them with the ORIGINAL chart values before a pointwise phase
witness is assembled into a function. This is only coordinate choice for
the SAME states, never an orbit/physical-phase selection. No phase
continuity, derivative, future chart or quiet nonexit is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceQuietChartPaths
open Set Vortex FullChartSmooth SourceQuietChartClosure CanonicalQuietStopMonitorsC1

/-- Public value trace for the genuine global stable observation. -/
theorem stableValue_eq_actualV {p:Plane×Plane}
    (h:(1/4:ℝ)≤Intrinsic.A p.1 p.2*Intrinsic.R p.1 p.2):
    stableValue p=ActualSaddle.V p.1 p.2:=by
  have he:Intrinsic.A p.1 (-p.2)*Intrinsic.R p.1 (-p.2)=Intrinsic.A p.1 p.2*Intrinsic.R p.1 p.2:=by
    simp only [Intrinsic.A,Intrinsic.R,Complex.normSq_neg,norm_neg]
  rw [stableValue,ContinuousUnstableObservable.eq_actualU (by rwa [he])]
  unfold ActualSaddle.U ActualSaddle.V ActualSaddle.X ActualSaddle.Y Intrinsic.A Intrinsic.R Intrinsic.B
  simp only [Complex.normSq_neg,norm_neg,star_neg,mul_neg,Complex.neg_re,neg_neg,neg_div,sub_eq_add_neg]

theorem coordinates {x:AxesOffset} (hx:x∈sourceBox):
    let A:=Intrinsic.A x.1.1 x.1.2
    let U:=ContinuousUnstableObservable.value x.1
    let V:=stableValue x.1
    U=ActualSaddle.U x.1.1 x.1.2 ∧ V=ActualSaddle.V x.1.1 x.1.2 ∧
    |A-1|≤1/16 ∧ |U|≤1/16 ∧ |V|≤1/16 ∧ ‖x.2‖≤1/16 ∧
    ∃θ:ℝ,x=inverseTuple ((A,U,V),(θ,x.2)):=by
  dsimp only
  obtain ⟨p,hp,hξ,rfl⟩:=hx
  have hA:|p.1.1-1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [hp.1.1,hp.1.2]
  have hU:|p.1.2.1|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [hp.2.1.1,hp.2.1.2]
  have hV:|p.1.2.2|≤1/16:=by
    apply abs_le.mpr
    constructor <;> linarith only [hp.2.2.1,hp.2.2.2]
  have hCoord:=SourceShapePathRegularity.coordinates_eq p hp rfl
  have hQuarter:(1/4:ℝ)≤Intrinsic.A (inverseTuple p).1.1 (inverseTuple p).1.2*
      Intrinsic.R (inverseTuple p).1.1 (inverseTuple p).1.2:=
    (by norm_num : (1/4:ℝ)≤105/128).trans
      (ContinuousUnstableObservable.source_box_margin p.1.1 p.1.2.1 p.1.2.2 p.2.1 hA hU hV)
  have hUEq:=ContinuousUnstableObservable.eq_actualU hQuarter
  have hVEq:=stableValue_eq_actualV hQuarter
  refine ⟨hUEq,hVEq,?_,?_,?_,hξ,p.2.1,?_⟩
  · rwa [hCoord.1]
  · rwa [hUEq,hCoord.2.1]
  · rwa [hVEq,hCoord.2.2]
  · rw [hUEq,hVEq,hCoord.1,hCoord.2.1,hCoord.2.2]
    rfl

/-- Choice assembles ONLY the actual geometric phase witnesses. The other
four observations remain their fixed literal formulas on the whole domain. -/
theorem exists_phase {X:Type*} (γ:X→AxesOffset) (S:Set X)
    (hγ:∀t∈S,γ t∈sourceBox):
    let A:=fun t=>Intrinsic.A (γ t).1.1 (γ t).1.2
    let U:=fun t=>ContinuousUnstableObservable.value (γ t).1
    let V:=fun t=>stableValue (γ t).1
    let ξ:=fun t=>(γ t).2
    ∃θ:X→ℝ,∀t∈S,|A t-1|≤1/16 ∧ |U t|≤1/16 ∧ |V t|≤1/16 ∧ ‖ξ t‖≤1/16 ∧
      γ t=inverseTuple ((A t,U t,V t),(θ t,ξ t)):=by
  dsimp only
  classical
  have hEach (t:X):∃θ:ℝ,t∈S→
      |Intrinsic.A (γ t).1.1 (γ t).1.2-1|≤1/16 ∧
      |ContinuousUnstableObservable.value (γ t).1|≤1/16 ∧ |stableValue (γ t).1|≤1/16 ∧
      ‖(γ t).2‖≤1/16 ∧ γ t=inverseTuple ((Intrinsic.A (γ t).1.1 (γ t).1.2,
        ContinuousUnstableObservable.value (γ t).1,stableValue (γ t).1),(θ,(γ t).2)):=by
    by_cases ht:t∈S
    · obtain ⟨_,_,hA,hU,hV,hξ,θ,hEq⟩:=coordinates (hγ t ht)
      exact ⟨θ,fun _=>⟨hA,hU,hV,hξ,hEq⟩⟩
    · exact ⟨0,fun h=>(ht h).elim⟩
  choose θ hθ using hEach
  exact ⟨θ,fun t ht=>hθ t ht⟩

end EulerLean.Patch.SourceQuietChartPaths
