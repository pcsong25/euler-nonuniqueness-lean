/-
Actual CLOSED corrected-norm continuity from original moving growth,
source PDF87 including the full initial radius kappa=1/4. Initial strong
weighted-state continuity needs no analytic gap. At positive times the
strict strip-speed difference supplies a genuine compact-interval gap.
No STOP bound, raw initial-J bound, contour ODE, material derivative,
energy inequality or dissipation-integrability assumption is used.
-/
import EulerLean.Patch.MaterialInitialStateContinuity
import EulerLean.Patch.MaterialMovingStateRegularity

noncomputable section
namespace EulerLean.Patch.MaterialMovingInitialContinuity
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology
local notation "E"=>Space ℤ

theorem source_continuity {ρ κ v w B η ε T:ℝ} (hT:0<T) (hη:0<η) (hε:ε^2=1)
    (hκ:κ≤1/4) (hv:0≤v) (hvw:v<w) {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
    (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-v*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤1/1024)
    (hRawBound:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s)
    (hMoment:∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
      MaterialDiskForcingTime.firstMoment μ τ=c (τ/η^2))
    {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe) {V:ℝ→Plane→Plane}
    (he:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    {U:Set (ℝ×Plane)} (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
    (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
    {R A:ℝ} (hA0:0≤A) (hR:0<R) (hηR:η≤R/4)
    (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
      (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
    (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
      ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A):
    (∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-w*s) 1 m*
      ‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖)) ∧
    ContinuousOn (fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s))
      (Icc (0:ℝ) T):=by
  let Q:ℝ→ℝ:=fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)
  have hdiff:0<w-v:=sub_pos.mpr hvw
  have hσ (s:ℝ) (hs:s∈Icc (0:ℝ) T):κ-v*s≤1/4:=by
    linarith only [mul_nonneg hv hs.1,hκ]
  have hInit:=MaterialInitialStateContinuity.initial_continuity hT hη hε hκ hv hvw.le hg hc
    hRawSum hRawBound hMoment hPe he hU hV hDiv hCurl hR hηR hTube hA
  have hQC:ContinuousOn Q (Icc 0 T):=by
    intro t ht
    by_cases ht0:t=0
    · subst t
      exact hInit.2.1
    have htpos:0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let a:=t/2
    have ha:0<a:=by dsimp only [a];positivity
    have hat:a<t:=by dsimp only [a];linarith only [htpos]
    have haT:a≤T:=hat.le.trans ht.2
    have hδ:0<(w-v)*a:=mul_pos hdiff ha
    have hsub:uIcc a T⊆Icc (0:ℝ) T:=by
      rw [uIcc_of_le haT]
      exact Icc_subset_Icc ha.le le_rfl
    have hGap (s:ℝ) (hs:s∈uIcc a T):κ-w*s+(w-v)*a≤κ-v*s:=by
      have has:a≤s:=(uIcc_of_le haT ▸ hs).1
      nlinarith only [mul_nonneg hdiff.le (sub_nonneg.mpr has)]
    have hReg:=MaterialMovingStateRegularity.source_regularity hT hη hε hg hc hMoment hPe he
      hU hV hDiv hCurl hR hηR hTube hA hA0 (by norm_num:(0:ℝ)≤1/1024) hδ hsub
      (fun s hs=>hσ s (hsub hs)) (fun s hs=>hRawSum s (hsub hs))
      (fun s hs=>hRawCap s (hsub hs)) (by fun_prop:ContinuousOn (fun s:ℝ=>κ-w*s) (uIcc a T)) hGap
    have htloc:t∈uIcc a T:=by rw [uIcc_of_le haT];exact ⟨hat.le,ht.2⟩
    apply (hReg.2.1 t htloc).mono_of_mem_nhdsWithin
    rw [uIcc_of_le haT]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat),self_mem_nhdsWithin] with s hs hst
    exact ⟨hs,hst.2⟩
  exact ⟨hInit.1,hQC⟩

end EulerLean.Patch.MaterialMovingInitialContinuity
