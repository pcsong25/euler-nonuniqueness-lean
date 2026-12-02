import EulerLean.Patch.WienerSourceContractC1
import EulerLean.Patch.SourceInteriorNormBoundsC1
import EulerLean.Patch.WienerUniformSourceTime
import EulerLean.Patch.WienerAdmissibleComparisonC1
import EulerLean.Patch.WienerAdmissibleDeformation
import EulerLean.Patch.WienerTerminalDini

/-!
# Literal source histories give the full physical comparison

Source PDF26--27 (3.15), (3.17), PDF87--88. The original histories use
ONLY interior material norms with actual closed spatial and interior C1
data, without temporal infinity. Initial disk certificates, current carrier,
centroid continuity and closed-time spatial bounds are derived before
the SAME functions/maps are restricted to H=min(T0,tau). Actual global
admissibility and the provided graphs' intrinsic mode identities supply
all continuity, original equations and weighted bounds required by the
proved comparison; none of these conclusions is an incoming certificate.

The endpoint difference has a TRUE weighted sum before the terminal
coefficient clamp is used. Only the graph coefficients are held fixed
after H, and this gives the FULL closed-time right-Dini inequality without
future PDE values or endpoint time jets. The original norm agrees with
that extension throughout the actual closed interval. Literal initial
disks derive both zero graphs and the proportional bound.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerSourceHistoryComparisonC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem comparison {T₀ τ η ε κ Λ J Q₀ L R M eStop:ℝ}
    (hT₀:0<T₀) (hτ:0<τ) (hη:0<η) (hη1:η≤1) (hε:ε^2=1)
    (hκ:0<κ) (hκmax:κ≤1/4) (hΛ:0≤Λ) (hTime:Λ*τ≤κ/4)
    (hR:0<R) (hM:0≤M) (hJ:0≤J) (hStop:0<eStop)
    (hStopCap:eStop≤min ((R/32)/64) (1/1024:ℝ))
    (hInitial:J*η^2≤eStop/8) (hηR:η≤(R/32)/16)
    (hAbs:(3/2:ℝ)*WienerDifferenceRadiusBounds.boundConstant M J (κ/2)≤Λ)
    {u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
    {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane}
    (hHistories:∀i,WienerSourceContractC1.History (T:=T₀) (η:=η) (ε:=ε) (R:=R) (M:=M)
      (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))
    (hAd:∀i,∀t∈Icc (0:ℝ) (min T₀ τ),AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (G:Fin 2→ℝ→E)
    (hModes:∀i,∀s∈Icc (0:ℝ) (min T₀ τ/η^2),coefficients (weight (κ/4) 1) (G i s)=
      WienerIntrinsicProfile.modes η (μ i (η^2*s))):
    let H:=min T₀ τ
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    let F:=fun t=>coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2))
    let D:=fun t=>wienerNorm (κ-Λ*t-κ/2) 1 (F t)
    let Dc:=WienerTerminalDini.terminalNorm κ Λ (κ/2) H 1 F
    let C:=WienerDifferenceRadiusBounds.boundConstant M J (κ/2)
    (∀i,G i 0=0) ∧ ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
      ContinuousOn D (Icc 0 H) ∧
      Summable (fun m=>weight (κ-Λ*H-κ/2) 1 m*‖F H m‖) ∧
      (∀t∈Icc (0:ℝ) H,Dc t=D t) ∧ ContinuousOn Dc (Icc 0 H) ∧
      (∀a∈Icc (0:ℝ) H,∀b∈Icc a H,D b≤D a+C*(∫s in a..b,D s+Δ s)) ∧
      (∀t∈Icc (0:ℝ) H,∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,(Dc (t+h)-Dc t)/h≤C*(Dc t+Δ t)+e) ∧
      (∀t∈Icc (0:ℝ) H,D t≤C*(∫s in 0..t,Δ s)*Real.exp (C*t)) ∧
      ∀t∈Icc (0:ℝ) H,Dc t≤C*(∫s in 0..t,Δ s)*Real.exp (C*t):=by
  classical
  simp only [WienerSourceContractC1.History] at hHistories
  choose hflow htransport hμ hSupport hU hVC hV hG hSlice hJac hDivClosed hCurlClosed hDiv hCurl hTube hNorm hfield hDisk using hHistories
  let H:=min T₀ τ
  let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
    (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
  let F:=fun t=>coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2))
  let D:=fun t=>wienerNorm (κ-Λ*t-κ/2) 1 (F t)
  let Dc:=WienerTerminalDini.terminalNorm κ Λ (κ/2) H 1 F
  let C:=WienerDifferenceRadiusBounds.boundConstant M J (κ/2)
  have hH:0<H:=lt_min hT₀ hτ
  have hHT:H≤T₀:=min_le_left _ _
  have hTimeH:Λ*H≤κ/4:=(mul_le_mul_of_nonneg_left (min_le_right T₀ τ) hΛ).trans hTime
  have hInitialData (i:Fin 2):=WienerSourceInitialData.initial_properties hT₀.le hη
    (hflow i) (htransport i) (hDisk i)
  have hBounds (i:Fin 2):=SourceInteriorNormBoundsC1.source_bounds hR hT₀ hM hη
    (hflow i) (htransport i) (hDisk i) (hSupport i) (hU i) (hG i) (hTube i) (hJac i) (hNorm i)
  have hRestricted (i:Fin 2):=WienerUniformSourceTime.restricted_transport hT₀ hτ
    (hflow i) (htransport i) (hμ i)
  have hClosed (t:ℝ) (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hHT⟩
  have hComparison:=WienerAdmissibleComparisonC1.comparison hH hη hη1 hε hκ hκmax hΛ hTimeH
    hR hM hJ hStop hStopCap hInitial hηR hAbs
    (fun i=>(hRestricted i).2.2.2.1) (fun i=>(hRestricted i).2.2.2.2.1)
    (fun i=>(hInitialData i).1 1) (fun i=>(hInitialData i).1 ⊤) (fun i=>(hInitialData i).2.2)
    (fun i=>(hRestricted i).2.2.2.2.2)
    (fun i=>(hVC i).mono (Set.prod_mono (Icc_subset_Icc le_rfl hHT) le_rfl))
    (fun i t ht=>hSlice i t (hClosed t ht))
    (fun i=>(hJac i).mono (fun p hp=>⟨hClosed p.1 hp.1,hp.2⟩))
    (fun i t ht=>hDivClosed i t (hClosed t ht))
    (fun i t ht=>hCurlClosed i t (hClosed t ht))
    (fun i t ht=>(hBounds i).2.1 t (hClosed t ht))
    (fun i t ht=>hfield i t (hClosed t ht)) hAd G hModes
  obtain ⟨hDeltaC,hDeltaI,hDC,hEnergy,hDini,hGronwall,hSame⟩:=hComparison
  have hZero (i:Fin 2):G i 0=0:=WienerInitialDiskCoefficients.state_eq_zero hη (hDisk i)
    (by simpa only [mul_zero] using hModes i 0 ⟨le_rfl,div_nonneg hH.le (sq_nonneg η)⟩)
  have hRange:∀t∈Icc (0:ℝ) H,κ/4≤κ/2-Λ*t:=by
    intro t ht
    have hh:=mul_le_mul_of_nonneg_left ht.2 hΛ
    linarith only [hh,hTimeH]
  let gPhysical:Fin 2→Icc (0:ℝ) H→E:=fun i t=>G i (t/η^2)
  have hModePhysical (i:Fin 2) (t:Icc (0:ℝ) H):coefficients (weight (κ/4) 1) (gPhysical i t)=
      WienerIntrinsicProfile.modes η (μ i t):=by
    have hs:(t:ℝ)/η^2∈Icc (0:ℝ) (H/η^2):=⟨div_nonneg t.property.1 (sq_nonneg η),
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hη)).mpr t.property.2⟩
    simpa only [gPhysical,mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')] using hModes i (t/η^2) hs
  have hCap:J*η^2≤1/1024:=by
    have hh:=hStopCap.trans (min_le_right _ _)
    linarith only [hInitial,hh]
  have hDef (i:Fin 2):=WienerAdmissibleDeformation.bounds (by positivity:0≤κ/4) hη hκ hCap
    (hAd i) hRange (gPhysical i) (hModePhysical i)
  have hEndSum (i:Fin 2):Summable (fun m=>weight (κ/2-Λ*H) 1 m*
      ‖coefficients (weight (κ/4) 1) (G i (H/η^2)) m‖):=by
    obtain ⟨_,_,_,_,_,_,hS,_,_,_,_⟩:=hDef i ⟨H,⟨hH.le,le_rfl⟩⟩
    exact (WienerNormalRemainder.summable_lower (k:=1) hS).1
  have hDifference:Summable (fun m=>weight (κ-Λ*H-κ/2) 1 m*‖F H m‖):=by
    have hh:=(RadialExteriorMonomialBounds.sub_bound (hEndSum 0) (hEndSum 1)).1
    rw [←WienerLogDifference.coefficients_sub] at hh
    simpa only [F,show κ-Λ*H-κ/2=κ/2-Λ*H by ring] using hh
  have hC:0≤C:=zero_le_one.trans (WienerDifferenceRadiusBounds.one_le_boundConstant hM hJ (by positivity))
  have hDeltaNonneg:∀t∈Icc (0:ℝ) H,0≤Δ t:=fun _ _=>ENNReal.toReal_nonneg
  have hFull:=WienerTerminalDini.dini_on_closed hH.le hΛ hC hDeltaNonneg hDifference hDini
  have hClampEq:∀t∈Icc (0:ℝ) H,Dc t=D t:=fun _ ht=>WienerTerminalDini.terminalNorm_eq ht.2
  have hClampC:ContinuousOn Dc (Icc 0 H):=hDC.congr hClampEq
  have hProportional:∀t∈Icc (0:ℝ) H,D t≤C*(∫s in 0..t,Δ s)*Real.exp (C*t):=
    hSame ((hZero 0).trans (hZero 1).symm)
  refine ⟨hZero,hDeltaC,hDeltaI,hDC,hDifference,hClampEq,hClampC,hEnergy,hFull,hProportional,?_⟩
  intro t ht
  change Dc t≤C*(∫s in 0..t,Δ s)*Real.exp (C*t)
  rw [hClampEq t ht]
  exact hProportional t ht

end EulerLean.Patch.WienerSourceHistoryComparisonC1
