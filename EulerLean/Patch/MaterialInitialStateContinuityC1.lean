import EulerLean.Patch.WienerInitialStateContinuity
import EulerLean.Patch.MovingHigherOrderWienerContinuity
import EulerLean.Patch.MaterialClosedDiskForcingC1

/-!
# Actual initial corrected-state continuity without an analytic gap at C1

Source PDF p.87. The SAME original graph identification and constructed
center equation derive actual first moments and centroid identity before
forcing coefficient continuity and closed order-one forcing summability.
Only spatially smooth compact stream slices and actual exterior/Jacobian
C1 on the interior physical tube are used; no Pe time derivative is taken.

Genuine raw moving sums and their retained growth bound give strong raw
state continuity at zero by the existing finite-head argument. Actual
inverse gain gives order two at the SAME inclusive kappa<=1/4. The proved
order-lowering tail gives strong moving inverse-state continuity with NO
analytic gap at zero. Coefficient injectivity identifies the literal
positive corrected state with the sum BEFORE taking norms, preserving
cancellation at the initial corrected value. No graph ODE, graph time
jet, supplied forcing/SUM/Q continuity, energy law or continuation enters.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialInitialStateContinuityC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace WienerRadiusRestriction
open scoped Topology
local notation "E"=>Space ℤ

section Source
variable {ρ η ε T:ℝ} (hρ:0<ρ) (hT:0<T) (hη:0<η) (hε:ε^2=1)
variable {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
variable (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
variable (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
variable (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
variable (hHigh:∀s∈Icc (0:ℝ) T,WienerProjections.low (g s)=0)
variable {Pe:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
variable (hsPe:∀τ∈Icc (0:ℝ) (η^2*T),∀x∉K,Pe (τ,x)=0)
variable (hPe:∀τ∈Icc (0:ℝ) (η^2*T),ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x)))
variable (hGPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hHPe:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2)
  (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s)
variable (hID:∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume] WienerPhysicalDensityFlow.density hρ.le 1 η g c τ)
variable {V:ℝ→Plane→Plane}
variable {U:Set (ℝ×Plane)} (hU:IsOpen U) (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) (η^2*T) ×ˢ univ))
variable (hV:ContDiffOn ℝ 1 (Function.uncurry V) U)
variable (hG:ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry V)) U)
variable (hDiv:∀p∈U,PlanarDivCurl.divergenceMap (fderiv ℝ (V p.1) p.2)=0)
variable (hCurl:∀p∈U,PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2)=0)
variable {R A M:ℝ} (hR:0<R) (hηR:η≤R/4) (hM:0≤M)
variable (hTube:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.closedBall (0:Plane) R,
  (τ,MaterialDiskForcingTime.firstMoment μ τ+z)∈U)
variable (hA:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖fderiv ℝ (V τ) (MaterialDiskForcingTime.firstMoment μ τ+z)‖≤A)
variable (hMat:∀τ∈Ioo (0:ℝ) (η^2*T),∀z∈Metric.sphere (0:Plane) R,
  ‖MaterialStreamHessian.materialJacobian (Function.uncurry V) (deriv (MaterialDiskForcingTime.firstMoment μ) τ)
    (τ,MaterialDiskForcingTime.firstMoment μ τ+z)‖≤M)
include hT hη hε hg hc hsmall hReal hHigh
include hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat

theorem initial_continuity {κ v w B:ℝ} (hκ:κ≤1/4) (hv:0≤v) (hvw:v≤w)
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-v*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawBound:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s):
    (∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-w*s) 1 m*
      ‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖)) ∧
    ContinuousWithinAt (fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s))
      (Icc (0:ℝ) T) 0 ∧
    ∃Z:Icc (0:ℝ) T→E,
      (∀s:Icc (0:ℝ) T,coefficients (weight (κ-w*s) 1) (Z s)=MaterialCorrectedDynamics.state ρ η ε g V μ s ∧
        ‖Z s‖=wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)) ∧
      ContinuousAt Z ⟨0,le_rfl,hT.le⟩:=by
  let I:=Icc (0:ℝ) T
  let t₀:I:=⟨0,le_rfl,hT.le⟩
  let r:I→ℝ:=fun s=>κ-w*s
  have hw:0≤w:=hv.trans hvw
  have hLow (s:I):Summable (fun m=>weight (r s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
      wienerNorm (r s) 1 (coefficients (weight ρ 1) (g s))≤
        wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s:=by
    let H:E:=ofCoefficients (weight_pos (κ-v*s) 1) (coefficients (weight ρ 1) (g s)) (hRawSum s s.property)
    have hH:coefficients (weight (κ-v*s) 1) H=coefficients (weight ρ 1) (g s):=
      coefficients_ofCoefficients (weight_pos (κ-v*s) 1) _ _
    have hrs:r s≤κ-v*s:=by dsimp only [r];nlinarith only [hvw,s.property.1]
    let L:E:=radiusOperator hrs 1 H
    have hL:coefficients (weight (r s) 1) L=coefficients (weight ρ 1) (g s):=by
      rw [physical_coefficients_radiusOperator,hH]
    refine ⟨?_,?_⟩
    · simpa only [hL] using summable_coefficients (weight_pos (r s) 1) L
    · have hn:‖H‖=wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s)):=by rw [norm_eq_wienerNorm,hH]
      rw [←hL,←norm_eq_wienerNorm]
      exact (WienerChartRadiusCompatibility.norm_radius_le hrs H).trans (hn.le.trans (hRawBound s s.property))
  let G:I→E:=fun s=>ofCoefficients (weight_pos (r s) 1) (coefficients (weight ρ 1) (g s)) (hLow s).1
  have hGcoeff (s:I):coefficients (weight (r s) 1) (G s)=coefficients (weight ρ 1) (g s):=
    coefficients_ofCoefficients (weight_pos (r s) 1) _ _
  have hCoeff (m:ℤ):Continuous (fun s:I=>coefficients (weight ρ 1) (g s) m):=
    (coefficientCLM (weight ρ 1) m).continuous.comp hg.domRestrict
  have hr:Continuous r:=by dsimp only [r];fun_prop
  have hExcess:Tendsto (fun s:I=>B*(s:ℝ)) (𝓝 t₀) (𝓝 0):=by
    have hh:Continuous (fun s:I=>B*(s:ℝ)):=by fun_prop
    simpa only [t₀,mul_zero] using hh.tendsto t₀
  have hAtSum:Summable (fun m=>weight κ 1 m*‖coefficients (weight ρ 1) (g 0) m‖):=by
    simpa only [mul_zero,sub_zero] using hRawSum 0 ⟨le_rfl,hT.le⟩
  have hOriginal:=WienerInitialStateContinuity.moving_state_tendsto 1 (fun s:I=>(hLow s).1) hAtSum
    (by simpa only [r,t₀,mul_zero,sub_zero] using hr.tendsto t₀)
    (fun m=>by simpa only [t₀] using (hCoeff m).tendsto t₀) hExcess
    (Eventually.of_forall (fun s:I=>(hLow s).2))
  have hGC:ContinuousAt G t₀:=by
    simpa only [ContinuousAt,G,r,t₀,mul_zero,sub_zero] using hOriginal.1
  have hForce:=MaterialClosedDiskForcingC1.forcing_bound hρ hT hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat hκ
  have hForceAC:=MaterialDiskForcingTimeC1.forcing_coefficient_ac hρ hT.le hη hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hT hU hVC hV hG hDiv hCurl hR hηR hκ hM hTube hA hMat
  have hForceC (m:ℤ):ContinuousOn (fun s=>MaterialDiskForcingTime.forcing η V μ s m) (Icc 0 T):=
    (hForceAC m).1.continuousOn
  have hInvSum (s:I):Summable (fun m=>weight κ 2 m*‖inverse ε (MaterialDiskForcingTime.forcing η V μ s) m‖):=
    (inverse_gain hε _ (hForce s s.property).1).2.1
  have hInvBound (s:I):wienerNorm κ 2 (inverse ε (MaterialDiskForcingTime.forcing η V μ s))≤
      16*DiskForcingCoefficients.boundConstant*A*η^2:=by
    have hh:=inverse_gain hε _ (hForce s s.property).1
    have hn:0≤wienerNorm κ 1 (inverse ε (MaterialDiskForcingTime.forcing η V μ s)):=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos κ 1 m).le (norm_nonneg _))
    linarith only [hh.2.2,(hForce s s.property).2,hn]
  have hInvC (m:ℤ):Continuous (fun s:I=>inverse ε (MaterialDiskForcingTime.forcing η V μ s) m):=by
    by_cases hm:2≤|(m:ℝ)|
    · simpa only [inverse,if_pos hm,Set.domRestrict_apply] using ((hForceC m).domRestrict).div_const (frequency ε m)
    · simp only [inverse,if_neg hm]
      exact continuous_const
  have hle (s:I):r s≤κ:=by
    have hh:=mul_nonneg hw s.property.1
    dsimp only [r]
    linarith only [hh]
  obtain ⟨H,hHC,hH,_⟩:=MovingHigherOrderWienerContinuity.continuous_state 1
    hInvSum hInvBound hInvC hr hle
  let S:I→E:=fun s=>G s+H s
  have hS (s:I):coefficients (weight (r s) 1) (S s)=MaterialCorrectedDynamics.state ρ η ε g V μ s:=by
    rw [WeightedWienerAlgebra.coefficients_add,hGcoeff,(hH s).2.1]
    rfl
  have hSum (s:I):Summable (fun m=>weight (r s) 1 m*‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖):=by
    simpa only [hS] using summable_coefficients (weight_pos (r s) 1) (S s)
  let Z:I→E:=fun s=>ofCoefficients (weight_pos (r s) 1) (MaterialCorrectedDynamics.state ρ η ε g V μ s) (hSum s)
  have hZE (s:I):Z s=G s+H s:=by
    apply WeightedWienerAlgebra.coefficients_injective (weight_pos (r s) 1)
    rw [coefficients_ofCoefficients]
    exact (hS s).symm
  have hZC:ContinuousAt Z t₀:=by
    have heq:Z=fun s=>G s+H s:=funext hZE
    rw [heq]
    exact hGC.add hHC.continuousAt
  have hZ (s:I):coefficients (weight (r s) 1) (Z s)=MaterialCorrectedDynamics.state ρ η ε g V μ s:=
    coefficients_ofCoefficients (weight_pos (r s) 1) _ _
  have hNorm (s:I):‖Z s‖=wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s):=by
    rw [norm_eq_wienerNorm,hZ]
  refine ⟨fun s hs=>hSum ⟨s,hs⟩,?_,Z,fun s=>⟨hZ s,hNorm s⟩,hZC⟩
  apply (continuousWithinAt_iff_continuousAt_domRestrict _ (show 0∈Icc (0:ℝ) T from ⟨le_rfl,hT.le⟩)).mpr
  have heq:(fun s:I=>‖Z s‖)=fun s:I=>wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s):=
    funext hNorm
  change ContinuousAt (fun s:I=>wienerNorm (r s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)) t₀
  rw [←heq]
  exact hZC.norm

/-- Closed moving corrected norm continuity from the actual initial no-gap result
and genuine positive-time strip gaps. -/
theorem source_continuity (hA0:0≤A) {κ v w B:ℝ} (hκ:κ≤1/4) (hv:0≤v) (hvw:v<w)
    (hRawSum:∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-v*s) 1 m*
      ‖coefficients (weight ρ 1) (g s) m‖))
    (hRawCap:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤1/1024)
    (hRawBound:∀s∈Icc (0:ℝ) T,wienerNorm (κ-v*s) 1 (coefficients (weight ρ 1) (g s))≤
      wienerNorm κ 1 (coefficients (weight ρ 1) (g 0))+B*s):
    (∀s∈Icc (0:ℝ) T,Summable (fun m=>weight (κ-w*s) 1 m*
      ‖MaterialCorrectedDynamics.state ρ η ε g V μ s m‖)) ∧
    ContinuousOn (fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s))
      (Icc (0:ℝ) T):=by
  let Q:ℝ→ℝ:=fun s=>wienerNorm (κ-w*s) 1 (MaterialCorrectedDynamics.state ρ η ε g V μ s)
  have hdiff:0<w-v:=sub_pos.mpr hvw
  have hσ (s:ℝ) (hs:s∈Icc (0:ℝ) T):κ-v*s≤1/4:=by
    linarith only [mul_nonneg hv hs.1,hκ]
  have hInit:=initial_continuity hρ hT hη hε hg hc hsmall hReal hHigh
    hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat
    hκ hv hvw.le hRawSum hRawBound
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
    have hReg:=MaterialClosedDiskForcingC1.source_regularity hρ hT hη hε hg hc hsmall hReal hHigh
      hK hsPe hPe hGPe hHPe hCD hID hU hVC hV hG hDiv hCurl hR hηR hM hTube hA hMat
      hA0 (by norm_num:(0:ℝ)≤1/1024) hδ hsub
      (fun s hs=>hσ s (hsub hs)) (fun s hs=>hRawSum s (hsub hs))
      (fun s hs=>hRawCap s (hsub hs)) (by fun_prop:ContinuousOn (fun s:ℝ=>κ-w*s) (uIcc a T)) hGap
    have htloc:t∈uIcc a T:=by rw [uIcc_of_le haT];exact ⟨hat.le,ht.2⟩
    apply (hReg.2.1 t htloc).mono_of_mem_nhdsWithin
    rw [uIcc_of_le haT]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat),self_mem_nhdsWithin] with s hs hst
    exact ⟨hs,hst.2⟩
  exact ⟨hInit.1,hQC⟩

end Source
end EulerLean.Patch.MaterialInitialStateContinuityC1
