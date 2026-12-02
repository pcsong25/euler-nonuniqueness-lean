/-
Actual difference norm continuity and integrability below MOVING available
strips, source PDF87--88. Both physical coefficient arrays have genuine
higher order1 weighted sums and uniform caps. Their true weighted difference
sum and triangle bound come first. A fixed half-gap derives actual order2
summability and a uniform order2 cap at an intermediate MOVING strip.
The proved moving-higher uniform-tail theorem then gives both lower norms
continuous, and compact-interval integrability follows. No higher-strip
Banach path, fixed higher radius, derivative, energy or PDE is assumed.
-/
import EulerLean.Patch.MovingHigherWienerContinuity
import EulerLean.Patch.RadialExteriorMonomialBounds

noncomputable section
namespace EulerLean.Patch.WienerMovingDifferenceContinuity
open Set Filter MeasureTheory CircularMultiplier
open scoped Topology

theorem continuous_norms {α:Type*} [TopologicalSpace α] {δ M:ℝ} (hδ:0<δ)
    {σ r:α→ℝ} {f g:α→ℤ→ℂ}
    (hfs:∀t,Summable (fun m=>weight (σ t) 1 m*‖f t m‖))
    (hgs:∀t,Summable (fun m=>weight (σ t) 1 m*‖g t m‖))
    (hfM:∀t,wienerNorm (σ t) 1 (f t)≤M) (hgM:∀t,wienerNorm (σ t) 1 (g t)≤M)
    (hfC:∀m:ℤ,Continuous (fun t=>f t m)) (hgC:∀m:ℤ,Continuous (fun t=>g t m))
    (hr:Continuous r) (hGap:∀t,r t+δ≤σ t):
    (∀t,Summable (fun m=>weight (r t) 1 m*‖(f t-g t) m‖) ∧
      Summable (fun m=>weight (r t) 2 m*‖(f t-g t) m‖)) ∧
      Continuous (fun t=>wienerNorm (r t) 1 (f t-g t)) ∧
      Continuous (fun t=>wienerNorm (r t) 2 (f t-g t)):=by
  have hs (t:α):=RadialExteriorMonomialBounds.sub_bound (hfs t) (hgs t)
  have hM (t:α):wienerNorm (σ t) 1 (f t-g t)≤2*M:=by
    have hh:=(hs t).2.trans (add_le_add (hfM t) (hgM t))
    linarith only [hh]
  have hC (m:ℤ):Continuous (fun t=>(f t-g t) m):=(hfC m).sub (hgC m)
  obtain ⟨Y,hYC,hY,hNorm1⟩:=MovingHigherWienerContinuity.continuous_state hδ 1
    (fun t=>(hs t).1) hM hC hr hGap
  let mid:α→ℝ:=fun t=>σ t-δ/2
  have hmid (t:α):mid t<σ t:=by dsimp only [mid];linarith only [hδ]
  have hGain (t:α):=WienerDerivativeGain.weighted_bound (hmid t) 1 (hs t).1
  have hGainEq (t:α):WienerDerivativeGain.gainConstant (mid t) (σ t)=1+(δ/2)⁻¹:=by
    unfold WienerDerivativeGain.gainConstant
    dsimp only [mid]
    rw [sub_sub_cancel]
  have hMidM (t:α):wienerNorm (mid t) 2 (f t-g t)≤(1+(δ/2)⁻¹)*(2*M):=by
    have hh:=(hGain t).2
    rw [hGainEq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hM t) (by positivity))
  have hGapMid (t:α):r t+δ/2≤mid t:=by dsimp only [mid];linarith only [hGap t]
  obtain ⟨Z,hZC,hZ,hNorm2⟩:=MovingHigherWienerContinuity.continuous_state (half_pos hδ) 2
    (fun t=>(hGain t).1) hMidM hC hr hGapMid
  exact ⟨fun t=>⟨(hY t).1,(hZ t).1⟩,hNorm1,hNorm2⟩

theorem interval_properties {T δ M:ℝ} (hT:0≤T) (hδ:0<δ)
    {σ r:ℝ→ℝ} {f g:ℝ→ℤ→ℂ}
    (hfs:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (σ t) 1 m*‖f t m‖))
    (hgs:∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (σ t) 1 m*‖g t m‖))
    (hfM:∀t∈Icc (0:ℝ) T,wienerNorm (σ t) 1 (f t)≤M)
    (hgM:∀t∈Icc (0:ℝ) T,wienerNorm (σ t) 1 (g t)≤M)
    (hfC:∀m:ℤ,ContinuousOn (fun t=>f t m) (Icc 0 T))
    (hgC:∀m:ℤ,ContinuousOn (fun t=>g t m) (Icc 0 T))
    (hr:ContinuousOn r (Icc 0 T)) (hGap:∀t∈Icc (0:ℝ) T,r t+δ≤σ t):
    (∀t∈Icc (0:ℝ) T,Summable (fun m=>weight (r t) 1 m*‖(f t-g t) m‖) ∧
      Summable (fun m=>weight (r t) 2 m*‖(f t-g t) m‖)) ∧
      ContinuousOn (fun t=>wienerNorm (r t) 1 (f t-g t)) (Icc 0 T) ∧
      ContinuousOn (fun t=>wienerNorm (r t) 2 (f t-g t)) (Icc 0 T) ∧
      IntervalIntegrable (fun t=>wienerNorm (r t) 1 (f t-g t)) volume 0 T ∧
      IntervalIntegrable (fun t=>wienerNorm (r t) 2 (f t-g t)) volume 0 T:=by
  have hh:=continuous_norms (α:=Icc (0:ℝ) T) hδ
    (fun t=>hfs t t.property) (fun t=>hgs t t.property)
    (fun t=>hfM t t.property) (fun t=>hgM t t.property)
    (fun m=>(hfC m).domRestrict) (fun m=>(hgC m).domRestrict) hr.domRestrict (fun t=>hGap t t.property)
  have h1:ContinuousOn (fun t=>wienerNorm (r t) 1 (f t-g t)) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hh.2.1
  have h2:ContinuousOn (fun t=>wienerNorm (r t) 2 (f t-g t)) (Icc 0 T):=
    continuousOn_iff_continuous_domRestrict.mpr hh.2.2
  exact ⟨fun t ht=>hh.1 ⟨t,ht⟩,h1,h2,h1.intervalIntegrable_of_Icc hT,h2.intervalIntegrable_of_Icc hT⟩

end EulerLean.Patch.WienerMovingDifferenceContinuity
