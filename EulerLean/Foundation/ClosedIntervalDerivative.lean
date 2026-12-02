import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Genuine closed-interval derivatives from an actual integral equation

A continuous rate is extended by the primary continuous interval projection.
Its true integral primitive has a global derivative, and its values agree
with the ORIGINAL curve on the closed interval before derivative congruence.
The conclusion is ONLY HasDerivWithinAt on that interval, including endpoints;
no derivative of the original arbitrary outside-interval values is inferred.
This is endpoint calculus data for source PDF pp.30--32, not a material-Jacobian
extension, PDE hypothesis or construction of a stopped history.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.ClosedIntervalDerivative
open Set Filter MeasureTheory
open scoped Topology

theorem of_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a≤b) {f g : ℝ→E}
    (hg : ContinuousOn g (Icc a b))
    (he : ∀ t∈Icc a b,f t=f a+∫ s in a..t,g s) :
    ∀ t∈Icc a b,HasDerivWithinAt f (g t) (Icc a b) t := by
  let G : ℝ→E:=fun s=>g (Set.projIcc a b hab s)
  have hG : Continuous G:=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_projIcc
  have hEq (s:ℝ) (hs:s∈Icc a b) : G s=g s:=by
    dsimp only [G]
    rw [projIcc_of_mem hab hs]
  have hIntegral (t:ℝ) (ht:t∈Icc a b) :
      (∫ s in a..t,G s)=∫ s in a..t,g s:=by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [uIcc_of_le ht.1] at hs
    exact hEq s ⟨hs.1,hs.2.trans ht.2⟩
  intro t ht
  have hD : HasDerivAt (fun s=>f a+∫ v in a..s,G v) (g t) t:=by
    rw [←hEq t ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a t)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add _
  apply hD.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  rw [hIntegral s hs]
  exact he s hs

end EulerLean.ClosedIntervalDerivative
