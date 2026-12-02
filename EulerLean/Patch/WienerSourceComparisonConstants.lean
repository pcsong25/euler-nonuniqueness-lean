import EulerLean.Patch.WienerAdmissibleGraph
import EulerLean.Patch.WienerSourceObserverBound
import EulerLean.Patch.WienerDifferenceRadiusBounds

/-!
# One fixed source comparison constant

Source PDF27 (3.16)--(3.19). This numerical choice precedes every scale,
time and history. Besides the graph and Gronwall constants it dominates
the observer coefficient TIMES the absolute graph constant. That product
retains the literal extra eta² multiplying Delta inside (3.19), rather
than replacing the resulting eta^4 term by a weaker eta² term.

The integral consumer derives genuine restricted integrability and
nonnegativity before bounding the exponential uniformly. The observer
consumer is scalar algebra applied to an actual raw bound upstream.
Neither consumer supplies a PDE, graph estimate or comparison law.
-/

noncomputable section
namespace EulerLean.Patch.WienerSourceComparisonConstants
open Set MeasureTheory

def boundConstant (R κ J A τ:ℝ):ℝ:=
  max (WienerAdmissibleGraph.boundConstant κ J)
    (max (WienerSourceObserverBound.observerConstant R*max 1 J)
      (max 1 (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
        Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ))))

theorem bounds {R κ J A τ:ℝ} (hκ:0<κ) (hJ:0≤J) (hA:0≤A) (hτ:0≤τ):
    1≤boundConstant R κ J A τ ∧
      WienerAdmissibleGraph.boundConstant κ J≤boundConstant R κ J A τ ∧
      WienerSourceObserverBound.observerConstant R≤boundConstant R κ J A τ ∧
      WienerDifferenceRadiusBounds.boundConstant A J (κ/2)≤boundConstant R κ J A τ ∧
      WienerSourceObserverBound.observerConstant R*max 1 J≤boundConstant R κ J A τ ∧
      WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
        Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ)≤boundConstant R κ J A τ:=by
  have hGraph:WienerAdmissibleGraph.boundConstant κ J≤boundConstant R κ J A τ:=le_max_left _ _
  have hProduct:WienerSourceObserverBound.observerConstant R*max 1 J≤boundConstant R κ J A τ:=
    (le_max_left _ _).trans (le_max_right _ _)
  have hExp:WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
      Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ)≤boundConstant R κ J A τ:=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hObs0:0≤WienerSourceObserverBound.observerConstant R:=
    zero_le_one.trans (WienerSourceObserverBound.one_le_observerConstant R)
  have hObs:WienerSourceObserverBound.observerConstant R≤boundConstant R κ J A τ:=
    (le_mul_of_one_le_right hObs0 (le_max_left _ _)).trans hProduct
  have hDiff0:0≤WienerDifferenceRadiusBounds.boundConstant A J (κ/2):=
    zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hA hJ (by positivity))
  have hDiff:WienerDifferenceRadiusBounds.boundConstant A J (κ/2)≤boundConstant R κ J A τ:=
    (le_mul_of_one_le_right hDiff0 (Real.one_le_exp_iff.mpr (mul_nonneg hDiff0 hτ))).trans hExp
  exact ⟨(le_max_left 1 _).trans hGraph,hGraph,hObs,hDiff,hProduct,hExp⟩

theorem uniform_gronwall {R κ J A τ H:ℝ} (hκ:0<κ) (hJ:0≤J) (hA:0≤A) (hτ:0≤τ)
    (hHτ:H≤τ) {D Δ:ℝ→ℝ} (hI:IntervalIntegrable Δ volume 0 H)
    (hΔ:∀s∈Icc (0:ℝ) H,0≤Δ s)
    (hGrowth:∀t∈Icc (0:ℝ) H,D t≤WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
      (∫s in 0..t,Δ s)*Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*t)):
    ∀t∈Icc (0:ℝ) H,IntervalIntegrable Δ volume 0 t ∧
      D t≤boundConstant R κ J A τ*(∫s in 0..t,Δ s):=by
  have hCd:0≤WienerDifferenceRadiusBounds.boundConstant A J (κ/2):=
    zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hA hJ (by positivity))
  have hC:WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
      Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ)≤boundConstant R κ J A τ:=
    (bounds hκ hJ hA hτ).2.2.2.2.2
  intro t ht
  have hIt:IntervalIntegrable Δ volume 0 t:=hI.mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  have hNonneg:0≤∫s in 0..t,Δ s:=intervalIntegral.integral_nonneg ht.1
    (fun s hs=>hΔ s ⟨hs.1,hs.2.trans ht.2⟩)
  have hExp:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hHτ) hCd)
  refine ⟨hIt,(hGrowth t ht).trans ?_⟩
  calc
    _≤WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*(∫s in 0..t,Δ s)*
        Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ):=
      mul_le_mul_of_nonneg_left hExp (mul_nonneg hCd hNonneg)
    _=(WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*
        Real.exp (WienerDifferenceRadiusBounds.boundConstant A J (κ/2)*τ))*(∫s in 0..t,Δ s):=by ring
    _≤boundConstant R κ J A τ*(∫s in 0..t,Δ s):=mul_le_mul_of_nonneg_right hC hNonneg

theorem uniform_observer {R κ J A τ η D Δ E:ℝ} (hκ:0<κ) (hJ:0≤J) (hA:0≤A)
    (hτ:0≤τ) (hD:0≤D) (hΔ:0≤Δ)
    (hRaw:E≤96*η^2/R*(A*D+J*η^2*Δ)):
    E≤boundConstant R κ J A τ*η^2*(A*D+η^2*Δ):=by
  obtain ⟨_,_,hObs,_,hProduct,_⟩:=bounds (R:=R) hκ hJ hA hτ
  have h96:96/R≤WienerSourceObserverBound.observerConstant R:=le_max_right _ _
  have hObs0:0≤WienerSourceObserverBound.observerConstant R:=
    zero_le_one.trans (WienerSourceObserverBound.one_le_observerConstant R)
  have h96J:96/R*J≤boundConstant R κ J A τ:=
    (mul_le_mul_of_nonneg_right h96 hJ).trans
      ((mul_le_mul_of_nonneg_left (le_max_right 1 J) hObs0).trans hProduct)
  have hFirst:=mul_le_mul_of_nonneg_right (h96.trans hObs) (mul_nonneg hA hD)
  have hSecond:=mul_le_mul_of_nonneg_right h96J (mul_nonneg (sq_nonneg η) hΔ)
  have hh:=mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) (sq_nonneg η)
  apply hRaw.trans
  convert hh using 1 <;> ring

end EulerLean.Patch.WienerSourceComparisonConstants
