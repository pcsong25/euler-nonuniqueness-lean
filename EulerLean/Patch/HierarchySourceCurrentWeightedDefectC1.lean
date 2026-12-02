import EulerLean.Patch.HierarchySourceUnstableDifferenceC1
import EulerLean.Patch.HierarchySourceDefectErrorBudgetC1
import EulerLean.Patch.SourceQuietChartPaths
import EulerLean.Patch.SourceChartPhysicalRadiusC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.TransportedCanonicalReference
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Foundation.EntranceReferenceIntegralBound

/-!
# Actual current weighted source-defect cost at full original age

Printed34--35,(4.8)--(4.9). Genuine original transport supplies the
actual coordinate AC and current weighted scalar cost. The true affine
Jacobian and adjacent L1 split retain the exact preactivation integral.
The SAME original-zero defect budget retains stable/offset/error costs.
Early current prefixes need no future entrance or positive lower weight.
No proportional forcing, final allowance or concentration is concluded.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceCurrentWeightedDefectC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference
open scoped ENNReal Topology

def axes (q L:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):FullChartSmooth.AxesOffset:=
  CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (μ n i t)))
def action (q L:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):ℝ:=
  Intrinsic.A (axes q L n μ t).1.1 (axes q L n μ t).1.2
def unstable (q L:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):ℝ:=
  ContinuousUnstableObservable.value (axes q L n μ t).1
def stable (q L:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):ℝ:=
  CanonicalQuietStopMonitorsC1.stableValue (axes q L n μ t).1
def offset (q L:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ):Plane:=
  (axes q L n μ t).2

/-- Genuine full-age integrability and the uncoarsened original defect estimate; OUTPUT only. -/
def RawData (q L r Cvar Tend:ℝ) (n:ℕ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Sf:=Tend/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let V:=ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω t)))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
  let W:=fun v=>(PrescribedExteriorTransport.sourceDefect strength ν V
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ)
  let err:=fun v=>(8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) V v)*
    ∑i,variance (ν i v)
  let XB:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
    Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
  let EB:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
  Integrable W ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    Integrable (fun v=>|unstable q L n μ (time 0 τ v)|) ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    Integrable (fun v=>|stable q L n μ (time 0 τ v)|) ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    Integrable (fun v=>‖offset q L n μ (time 0 τ v)‖) ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    Integrable err ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    ∀z∈Icc (0:ℝ) Sf,(∫v in 0..z,W v)≤HierarchySourceDefectBoundC1.shapeConstant*
      ((∫v in 0..z,|unstable q L n μ (time 0 τ v)|)+
        (∫v in 0..z,|stable q L n μ (time 0 τ v)|)+XB)+256*Scales.h L^Scales.beta q*Tend+EB/τ

theorem prefix_bound : ∃C:ℝ,0<C ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
    ∀{H q L δ r Cvar tin S:ℝ} (_hH:0<H) (_hH1:H≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    (_hr:0<r) (_hrmax:r≤1/16) (_hCvar:0≤Cvar) {n N:ℕ} (_hnN:n≤N)
    (_hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (_htin:0≤tin) (_hS:0≤S) (_hEnd:tin+Scales.tau q L n*S≤H)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn H (Ω κ) (Ω0 κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω0 κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω0 κ) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀κ,∀k≤N,∀i,Flow.ExactTransportOn H (μ κ k i) (μ0 κ k i) (X κ))
    (_hInit:∀κ,Ω0 κ=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 κ))
    (_h1:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) 1 volume)
    (_hTop:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 κ k i x)
    (_hmass:∀κ,∀k≤N,∀i,(∫x:Plane,μ0 κ k i x)=1)
    (_hc:∀κ,∀k≤N,∀i,HasCompactSupport (μ0 κ k i))
    (_hμ:∀κ,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ κ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane))),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let Tend:=tin+τ*S
    let s0:=tin/τ
    let Sfull:=Tend/τ
    let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
    let νfull:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
    let νevent:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
    let Ae:=fun κ s=>action q L n (μ κ) (time tin τ s)
    let Ue:=fun κ s=>unstable q L n (μ κ) (time tin τ s)
    let Ve:=fun κ s=>stable q L n (μ κ) (time tin τ s)
    let Δ:=fun s=>Ue 1 s-Ue 0 s
    let a:=fun s=>effectiveRate (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)
    let Vevent:=fun κ=>ClusterVarianceDynamics.exteriorField strength (νevent κ)
      (velocity tin τ d (fun t=>canonicalVelocity (Ω κ t)))
    let Wfull:=fun s=>(PrescribedExteriorTransport.sourceDefect strength (νfull 1)
      (ClusterVarianceDynamics.exteriorField strength (νfull 1)
        (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))
      (SourceMeanCenter.center (νfull 1)) (deriv (SourceMeanCenter.center (νfull 1)))
      (fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)) s:ℝ)
    let Jpre:=(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)
    let Jstable:=∫v in 0..Sfull,|stable q L n (μ 1) (time 0 τ v)|
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀κ,∀t∈Icc (0:ℝ) Tend,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k i t x=0)→
    (∀κ,∀t∈Icc (0:ℝ) Tend,axes q L n (μ κ) t∈SourceQuietChartClosure.sourceBox)→
    (∀κ,∀v∈Icc (0:ℝ) Sfull,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (νfull κ) i v) r→νfull κ i v x=0)→
    (∀t∈Icc (0:ℝ) Tend,(∑i,variance (μ 1 n i t))≤4*Cvar*(Scales.a q L n)^2)→
    ∀Cinit:Plane,∀Uinit Vinit θinit:ℝ,
    (∀i,μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+d • CenteredGeometry.configuration 1 Uinit Vinit θinit 0 i))→
    ∀sEnt cw CW ε hStar b:ℝ,0≤sEnt→0<cw→0<CW→0<ε→0≤hStar→
    (∀s∈Icc (0:ℝ) S,|Ue 0 s|≤b)→Ccoef*b≤1/16→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*ε≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*ε)→
    (sEnt≤S→Δ S≤hStar)→
    (∀κ,AbsolutelyContinuousOnInterval (Ae κ) 0 S ∧ AbsolutelyContinuousOnInterval (Ue κ) 0 S ∧
      AbsolutelyContinuousOnInterval (Ve κ) 0 S) ∧
    AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧
    Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
    (∀s∈Ioo (0:ℝ) S,HasDerivAt Δ (a s*Δ s+
      Ue 0 s*(coefficientV (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ve 1 s-Ve 0 s)+
        coefficientA (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ae 1 s-Ae 0 s))+
      HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s-
      HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s) s ∧
      |HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s|+
        |HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s|≤
        C*((‖offset q L n (μ 1) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 1)) (Vevent 1) s)*
            (∑i,variance (νevent 1 i s)))+
          (‖offset q L n (μ 0) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 0)) (Vevent 0) s)*
            (∑i,variance (νevent 0 i s))))) ∧
    Integrable (fun s=>|Ue 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (S<sEnt→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*S) ∧
    (sEnt≤S→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      (∫v in 0..s0+σ,|unstable q L n (μ 1) (time 0 τ v)|)=Jpre+(∫s in 0..σ,|Ue 1 s|)) ∧
    (∀Mpre:ℝ,(∀t∈Icc (0:ℝ) tin,|unstable q L n (μ 1) t|≤Mpre)→Jpre≤Mpre*s0) ∧
    (∀s∈Icc (0:ℝ) S,0≤s0+s ∧ s0+s=time tin τ s/τ) ∧
    RawData q L r Cvar Tend n (μ 1) (Ω 1) ∧
    (∀z∈Icc (0:ℝ) Sfull,(∫v in 0..z,Wfull v)≤HierarchySourceDefectBoundC1.shapeConstant*
      (Jpre+b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))+Jstable+Xbudget)+
        256*Scales.h L^Scales.beta q*Tend+Ebudget/τ):=by
  obtain ⟨C,hC,Ccoef,hCcoef,hDifference⟩:=HierarchySourceUnstableDifferenceC1.exists_bound
  refine ⟨C,hC,Ccoef,hCcoef,?_⟩
  intro H q L δ r Cvar tin S hH hH1 hq hL hScale hδ hδmax hr hrmax hCvar n N hnN hMargin
    htin hS hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Tend:=tin+τ*S
  let s0:=tin/τ
  let Sf:=Tend/τ
  let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
  let nf:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
  let ne:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
  let AP:=fun κ=>action q L n (μ κ)
  let UP:=fun κ=>unstable q L n (μ κ)
  let VP:=fun κ=>stable q L n (μ κ)
  let ΞP:=fun κ=>offset q L n (μ κ)
  let AE:=fun κ s=>AP κ (time tin τ s)
  let UE:=fun κ s=>UP κ (time tin τ s)
  let VE:=fun κ s=>VP κ (time tin τ s)
  let Δ:=fun s=>UE 1 s-UE 0 s
  let eff:=fun s=>effectiveRate (AE 1 s,UE 1 s,VE 1 s) (AE 0 s,UE 0 s,VE 0 s)
  intro hcarrier hbox hSupp hVariance Cinit Uinit Vinit θinit hDisk
    ent cw CW ε hStar b hent hcw hCW hε hStar0 hQuiet hCoef hEntrance hWeighted hTerminal
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hlam:0<lambda:=lambda_pos
  have ht0:0≤Tend:=add_nonneg htin (mul_nonneg hτ.le hS)
  have hs00:0≤s0:=div_nonneg htin hτ.le
  have hSf0:0≤Sf:=div_nonneg ht0 hτ.le
  have hSf:Sf=s0+S:=by dsimp only [Sf,Tend,s0];field_simp [hτ.ne']
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S):time tin τ s∈Icc (0:ℝ) Tend:=by
    change 0≤tin+τ*s ∧ tin+τ*s≤tin+τ*S
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hTimeFull (s:ℝ) (hs:s∈Icc (0:ℝ) Sf):time 0 τ s∈Icc (0:ℝ) Tend:=by
    have hh:=mul_le_mul_of_nonneg_left hs.2 hτ.le
    dsimp only [Sf] at hh
    rw [mul_div_cancel₀ _ hτ.ne'] at hh
    exact ⟨by simpa only [time,zero_add] using mul_nonneg hτ.le hs.1,by simpa only [time,zero_add] using hh⟩
  have hZH (κ:Fin 2):ContDiff ℝ 1 (Z κ):=
    (TransportedCanonicalReference.bounds (M:=(eLpNorm (Ω0 κ) 1 volume).toReal+
      (eLpNorm (Ω0 κ) (ENNReal.ofReal q) volume).toReal) hH (by linarith only [hq])
      (hflow κ) (hΩtr κ) (hΩ1 κ) (hΩTop κ) le_rfl).1
  obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase
    (fun kt:Fin 2×ℝ=>axes q L n (μ kt.1) kt.2)
    {kt|kt.2∈Icc (0:ℝ) Tend} (fun kt ht=>hbox kt.1 kt.2 ht)
  let ΘP:=fun κ t=>θ (κ,t)
  have hCoord (κ:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) Tend):
      |AP κ t-1|≤1/16 ∧ |UP κ t|≤1/16 ∧ |VP κ t|≤1/16 ∧ ‖ΞP κ t‖≤1/16 ∧
      axes q L n (μ κ) t=FullChartSmooth.inverseTuple ((AP κ t,UP κ t,VP κ t),(ΘP κ t,ΞP κ t)):=
    hθ (κ,t) ht
  have hCurrentTop (κ:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):MemLp (μ κ n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow κ) (htr κ n hnN i)
      (hTop κ n hnN i) t ⟨ht.1,ht.2.trans hEnd⟩).1
  have hRad (κ:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) Tend):=
    SourceChartPhysicalRadiusC1.bound_at hd (fun i=>μ κ n i t) (hCurrentTop κ t ht)
      (fun _=>Z κ t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hcarrier κ t ht n hnN)
      (hCoord κ t ht).1 (hCoord κ t ht).2.1 (hCoord κ t ht).2.2.1
      (hCoord κ t ht).2.2.2.1 (hCoord κ t ht).2.2.2.2
  have hChartPhys (κ:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) Tend):
      CenteredChart.axesCLM (fun i=>d⁻¹ • center (μ κ n i t))=
        FullChartSmooth.inverseTuple ((AP κ t,UP κ t,VP κ t),(ΘP κ t,ΞP κ t)):=by
    have hm:(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ κ n i t)))=
      (fun i=>d⁻¹ • center (μ κ n i t)):=funext (fun i=>(hRad κ t ht).1 i |>.2.2)
    rw [←hm]
    exact (hCoord κ t ht).2.2.2.2
  have hCenters (κ:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i:Fin 4):
      centers (μ κ n) i t∈Metric.closedBall (Z κ t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hEnd⟩
    have hp:=ActiveTransportTransfer.properties_of_original_transport ((hflow κ).inverse_at t htH)
      (htr κ n hnN i t htH) (memLp_one_iff_integrable.mp (h1 κ n hnN i)) (hpos κ n hnN i)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow κ) (htr κ n hnN i)
        (h1 κ n hnN i) t htH).1 (hCurrentTop κ t ht i) hp.2.1
      (hp.2.2.trans (hmass κ n hnN i))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier κ t ht n hnN i)).2.2
  have hPhysC (κ:Fin 2):ContinuousOn (fun t i=>d⁻¹ • centers (μ κ n) i t) (Icc (0:ℝ) Tend):=
    continuousOn_pi.mpr (fun i=>
      (((CanonicalCentroidC1.centroid_c1 hH (hflow κ) (hΩtr κ) (hΩ1 κ) (hΩTop κ)
        (htr κ n hnN i) (memLp_one_iff_integrable.mp (h1 κ n hnN i)) (hc κ n hnN i)
        (hμ κ n hnN i)).2.1.continuousOn.mono Icc_subset_uIcc).mono
          (Icc_subset_Icc le_rfl hEnd)).const_smul d⁻¹)
  have hPC (κ:Fin 2):ContinuousOn (AP κ) (Icc (0:ℝ) Tend) ∧
      ContinuousOn (UP κ) (Icc (0:ℝ) Tend) ∧ ContinuousOn (VP κ) (Icc (0:ℝ) Tend) ∧
      ContinuousOn (ΞP κ) (Icc (0:ℝ) Tend):=
    SourceShapePathContinuity.continuous_coordinates _ (AP κ) (UP κ) (VP κ) (ΘP κ) (ΞP κ)
      (hPhysC κ) (fun t ht=>(hCoord κ t ht).1) (fun t ht=>(hCoord κ t ht).2.1)
      (fun t ht=>(hCoord κ t ht).2.2.1) (hChartPhys κ)
  have hCentEvent (κ:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4):
      centers (ne κ) i s=d⁻¹ • centers (μ κ n) i (time tin τ s):=
    (SourceNormalizedCentroidC1.source_data hH hd hτ hS htin hEnd (hflow κ) (hΩtr κ)
      (hΩ1 κ) (hΩTop κ) (htr κ n hnN i) (h1 κ n hnN i) (hTop κ n hnN i)
      (hc κ n hnN i) (hμ κ n hnN i)).2.2.1 s hs |>.2.2
  have hEventChart (κ:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      CenteredChart.axesCLM (fun i=>centers (ne κ) i s)=
        FullChartSmooth.inverseTuple ((AE κ s,UE κ s,VE κ s),(ΘP κ (time tin τ s),ΞP κ (time tin τ s))):=by
    rw [show (fun i=>centers (ne κ) i s)=(fun i=>d⁻¹ • centers (μ κ n) i (time tin τ s)) from
      funext (hCentEvent κ s hs)]
    exact hChartPhys κ _ (hTime s hs)
  have hDiff:=hDifference hH hq hL hScale hδ hδmax hnN hS htin hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop
    μ μ0 htr hInit h1 hTop hpos hmass hc hμ AE UE VE (fun κ s=>ΘP κ (time tin τ s))
    (fun κ s=>ΞP κ (time tin τ s))
    (fun κ s hs=>(hCoord κ _ (hTime s hs)).1)
    (fun κ s hs=>(hCoord κ _ (hTime s hs)).2.1)
    (fun κ s hs=>(hCoord κ _ (hTime s hs)).2.2.1)
    (fun κ s hs=>(hCoord κ _ (hTime s hs)).2.2.2.1) hEventChart
  have hEff (s:ℝ) (hs:s∈Icc (0:ℝ) S):lambda/2≤eff s:=
    hDiff.2.2.2.2.1 s hs ((mul_le_mul_of_nonneg_left (hQuiet s hs)
      (le_trans (by norm_num) hCcoef)).trans hCoef)
  have hShiftTime (s:ℝ):time 0 τ (s0+s)=time tin τ s:=by
    dsimp only [time,s0];field_simp;ring
  have hShiftDensity (κ:Fin 2) (s:ℝ) (i:Fin 4):nf κ i (s0+s)=ne κ i s:=by
    funext x
    dsimp only [nf,ne,SourceNormalizationExteriorC1.components]
    rw [hShiftTime]
  have hEventSupp (κ:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S):∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (ne κ) i s) r→ne κ i s x=0:=by
    have hqf:s0+s∈Icc (0:ℝ) Sf:=by rw [hSf];exact ⟨add_nonneg hs00 hs.1,add_le_add le_rfl hs.2⟩
    intro i
    have hh:=hSupp κ _ hqf i
    change ∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (nf κ) i (s0+s)) r→nf κ i (s0+s) x=0 at hh
    have hb:centers (nf κ) i (s0+s)=centers (ne κ) i s:=by
      change center (nf κ i (s0+s))=center (ne κ i s)
      rw [hShiftDensity κ s i]
    simpa only [hb,hShiftDensity κ s i] using hh
  have hSep (κ:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i j:Fin 4) (hji:j≠i):
      (1/2:ℝ)≤‖centers (ne κ) i s-centers (ne κ) j s‖:=by
    have hr:=OffsetErrors.configuration_reconstruction (fun k=>centers (ne κ) k s)
    have hi:=congrFun hr i
    have hj:=congrFun hr j
    rw [hEventChart κ s hs] at hi hj
    rw [←hi,←hj,add_sub_add_left_eq_sub]
    exact (CenteredGeometry.source_box_geometry _ _ _ _ _
      (hCoord κ _ (hTime s hs)).1 (hCoord κ _ (hTime s hs)).2.1
      (hCoord κ _ (hTime s hs)).2.2.1 (hCoord κ _ (hTime s hs)).2.2.2.1).2.2 i j hji.symm
  have hJet (s:ℝ) (hs:s∈Ioo (0:ℝ) S):=
    hDiff.2.2.2.2.2 s hs (fun κ=>Z κ (time tin τ s))
      (fun κ=>hcarrier κ _ (hTime s (Ioo_subset_Icc_self hs)))
      (fun κ=>hCenters κ _ (hTime s (Ioo_subset_Icc_self hs))) r (1/2) hr (by norm_num)
      (by convert hrmax using 1;norm_num) hMargin
      (fun κ=>hEventSupp κ s (Ioo_subset_Icc_self hs))
      (fun κ=>hSep κ s (Ioo_subset_Icc_self hs))
  have hTimeC:ContinuousOn (time tin τ) (Icc (0:ℝ) S):=by unfold time;fun_prop
  have hUEC:ContinuousOn (UE 1) (Icc (0:ℝ) S):=(hPC 1).2.1.comp hTimeC hTime
  have hUEI:Integrable (fun s=>|UE 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)):=
    hUEC.abs.integrableOn_compact isCompact_Icc
  have hEarly (he:S<ent):(∫s in 0..S,|UE 1 s|)≤b*S+2*hStar*S:=by
    have hh:=intervalIntegral.integral_mono_on hS
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hUEI) intervalIntegrable_const
      (fun s hs=>calc
        |UE 1 s|=|UE 0 s+Δ s|:=by dsimp only [Δ];rw [←add_sub_assoc,add_sub_cancel_left]
        _ ≤ |UE 0 s|+|Δ s|:=abs_add_le _ _
        _ ≤ b+2*hStar:=add_le_add (hQuiet s hs) (hEntrance s hs (hs.2.trans he.le)))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_add,mul_comm] using hh
  have hLate (he:ent≤S):(∫s in 0..S,|UE 1 s|)≤b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2)):=
    (EntranceReferenceIntegralBound.bound hent he lambda_pos hcw hCW hε hDiff.2.2.2.1
      ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hEff s ⟨hent.trans hs.1.le,hs.2.le⟩))
      (hDiff.2.1.continuousOn.mono Icc_subset_uIcc)
      ((hDiff.1 0).2.1.continuousOn.mono Icc_subset_uIcc)
      (fun s hs=>hEntrance s ⟨hs.1,hs.2.trans he⟩ hs.2) hWeighted (hTerminal he) hQuiet
      (fun s _=>by rw [←add_sub_assoc,add_sub_cancel_left])).2.2.2
  have hWeightedCost:(∫s in 0..S,|UE 1 s|)≤b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2)):=by
    by_cases he:ent≤S
    · exact hLate he
    · have he':S<ent:=lt_of_not_ge he
      exact (hEarly he').trans (by
        have hh:=mul_le_mul_of_nonneg_left he'.le (mul_nonneg (by norm_num : (0:ℝ)≤2) hStar0)
        have hp:0≤4*CW*hStar/(cw*(lambda/2)):=by positivity
        linarith only [hh,hp])
  have hPhysI:IntervalIntegrable (fun t=>|UP 1 t|) volume 0 Tend:=
    (hPC 1).2.1.abs.intervalIntegrable_of_Icc ht0
  have hPreI:IntervalIntegrable (fun t=>|UP 1 t|) volume 0 tin:=hPhysI.mono_set (by
    rw [uIcc_of_le htin,uIcc_of_le ht0]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right (mul_nonneg hτ.le hS)))
  have hSplit (σ:ℝ) (hσ:σ∈Icc (0:ℝ) S):
      (∫v in 0..s0+σ,|UP 1 (time 0 τ v)|)=(1/τ)*(∫t in 0..tin,|UP 1 t|)+(∫s in 0..σ,|UE 1 s|):=by
    have htσ:tin≤tin+τ*σ:=le_add_of_nonneg_right (mul_nonneg hτ.le hσ.1)
    have hσEnd:tin+τ*σ≤Tend:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.2 hτ.le)
    have hTailI:IntervalIntegrable (fun t=>|UP 1 t|) volume tin (tin+τ*σ):=hPhysI.mono_set (by
      rw [uIcc_of_le htσ,uIcc_of_le ht0];exact Icc_subset_Icc htin hσEnd)
    have hAllI:IntervalIntegrable (fun t=>|UP 1 t|) volume 0 (tin+τ*σ):=hPreI.trans hTailI
    have hClock:(0:ℝ)+τ*(s0+σ)=tin+τ*σ:=hShiftTime σ
    have hAll:=SourceNormalizationFrame.weighted_integral hτ 0 (s0+σ) 1
      (by rw [hClock];exact hAllI)
    have hTail:=SourceNormalizationFrame.weighted_integral hτ tin σ 1 hTailI
    have hAdd:=intervalIntegral.integral_add_adjacent_intervals hPreI hTailI
    have he:(∫s in 0..σ,|UE 1 s|)=(1/τ)*(∫t in tin..tin+τ*σ,|UP 1 t|):=by
      simpa only [one_mul,UE] using hTail.2
    calc
      _ = (1/τ)*(∫t in 0..(0:ℝ)+τ*(s0+σ),|UP 1 t|):=by simpa only [one_mul] using hAll.2
      _ = (1/τ)*((∫t in 0..tin,|UP 1 t|)+(∫t in tin..tin+τ*σ,|UP 1 t|)):=by rw [hClock,hAdd]
      _ = _:=by rw [mul_add,he]
  have hPreBound (Mpre:ℝ) (hM:∀t∈Icc (0:ℝ) tin,|UP 1 t|≤Mpre):
      (1/τ)*(∫t in 0..tin,|UP 1 t|)≤Mpre*s0:=by
    have hh:=intervalIntegral.integral_mono_on htin hPreI intervalIntegrable_const hM
    have hb: (∫t in 0..tin,|UP 1 t|)≤tin*Mpre:=by
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
    exact (mul_le_mul_of_nonneg_left hb (div_nonneg (by norm_num) hτ.le)).trans_eq (by dsimp only [s0];ring)
  let W:=fun s=>(PrescribedExteriorTransport.sourceDefect strength (nf 1)
    (ClusterVarianceDynamics.exteriorField strength (nf 1) (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))
    (SourceMeanCenter.center (nf 1)) (deriv (SourceMeanCenter.center (nf 1)))
    (fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)) s:ℝ)
  let XB:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
    Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
  let EB:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
  have hRaw:RawData q L r Cvar Tend n (μ 1) (Ω 1):=by
    by_cases ht:Tend=0
    · have hf:Sf=0:=by dsimp only [Sf];rw [ht,zero_div]
      have hNull (f:ℝ→ℝ):Integrable f ((volume:Measure ℝ).restrict (Icc 0 Sf)):=by
        simp only [hf,Icc_self,Measure.restrict_singleton,measure_singleton,zero_smul,integrable_zero_measure]
      refine ⟨hNull _,hNull _,hNull _,hNull _,hNull _,?_⟩
      intro z hz
      have hz0:z=0:=by change z∈Icc (0:ℝ) Sf at hz;rw [hf] at hz;exact le_antisymm hz.2 hz.1
      rw [hz0]
      simp only [intervalIntegral.integral_same,zero_add,ht,mul_zero,add_zero]
      have hX:0≤XB:=by
        have hc0:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=(sq_nonneg _).trans (le_max_right _ _)
        exact mul_nonneg (mul_nonneg hc0 (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
          (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
      have he0:0≤EB:=by dsimp only [EB];positivity
      exact add_nonneg (mul_nonneg ((by norm_num : (0:ℝ)≤1).trans
        HierarchySourceDefectBoundC1.one_le_shapeConstant) hX) (div_nonneg he0 hτ.le)
    · have htpos:0<Tend:=lt_of_le_of_ne ht0 (Ne.symm ht)
      have hSepPhys (t:ℝ) (ht:t∈Icc (0:ℝ) Tend) (i j:Fin 4) (hji:j≠i):
          (1/2:ℝ)≤‖d⁻¹ • centers (μ 1 n) i t-d⁻¹ • centers (μ 1 n) j t‖:=by
        have hh:=OffsetErrors.configuration_reconstruction (fun k=>d⁻¹ • centers (μ 1 n) k t)
        have hi:=congrFun hh i
        have hj:=congrFun hh j
        have hp:CenteredChart.axesCLM (fun k=>d⁻¹ • centers (μ 1 n) k t)=
          FullChartSmooth.inverseTuple ((AP 1 t,UP 1 t,VP 1 t),(ΘP 1 t,ΞP 1 t)):=hChartPhys 1 t ht
        rw [hp] at hi hj
        rw [←hi,←hj,add_sub_add_left_eq_sub]
        exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hCoord 1 t ht).1
          (hCoord 1 t ht).2.1 (hCoord 1 t ht).2.2.1 (hCoord 1 t ht).2.2.2.1).2.2 i j hji.symm
      have hh:=HierarchySourceDefectErrorBudgetC1.prefix_bounds htpos (hEnd.trans hH1) hq hL hScale hδ hδmax
        hr hrmax hCvar hnN hMargin ((hflow 1).restrict ht0 hEnd) ((hΩtr 1).restrict hEnd)
        (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) (fun k hk i=>(htr 1 k hk i).restrict hEnd)
        (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1)
        (fun k hk i=>IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ 1 k hk i) hEnd)
        ((hZH 1).continuous.continuousOn) (hcarrier 1) (hCenters 1)
        (AP 1) (UP 1) (VP 1) (ΘP 1) (ΞP 1)
        (fun t ht=>(hCoord 1 t ht).1) (fun t ht=>(hCoord 1 t ht).2.1)
        (fun t ht=>(hCoord 1 t ht).2.2.1) (fun t ht=>(hCoord 1 t ht).2.2.2.1)
        (hChartPhys 1) hSepPhys (fun t ht=>(hRad 1 t ht).2) hVariance Cinit Uinit Vinit θinit hDisk (hSupp 1)
      exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,fun z hz=>(hh.2.2.2.2.2 z hz).2.2.2⟩
  have hUCfull:ContinuousOn (fun v=>UP 1 (time 0 τ v)) (Icc (0:ℝ) Sf):=
    (hPC 1).2.1.comp (by unfold time;fun_prop) hTimeFull
  have hVCfull:ContinuousOn (fun v=>VP 1 (time 0 τ v)) (Icc (0:ℝ) Sf):=
    (hPC 1).2.2.1.comp (by unfold time;fun_prop) hTimeFull
  have hFullI:IntervalIntegrable (fun v=>|UP 1 (time 0 τ v)|) volume 0 Sf:=
    hUCfull.abs.intervalIntegrable_of_Icc hSf0
  have hStableI:IntervalIntegrable (fun v=>|VP 1 (time 0 τ v)|) volume 0 Sf:=
    hVCfull.abs.intervalIntegrable_of_Icc hSf0
  have hFullU:(∫v in 0..Sf,|UP 1 (time 0 τ v)|)≤
      (1/τ)*(∫t in 0..tin,|UP 1 t|)+b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2)):=by
    rw [hSf,hSplit S ⟨hS,le_rfl⟩]
    linarith only [hWeightedCost]
  refine ⟨hDiff.1,hDiff.2.1,hDiff.2.2.1,hDiff.2.2.2.1,hEff,?_,hUEI,hEarly,hLate,hSplit,hPreBound,?_,hRaw,?_⟩
  · intro s hs
    simpa only [show (1024:ℝ)/(1/2)^3=8192 by norm_num] using! hJet s hs
  · intro s hs
    refine ⟨add_nonneg hs00 hs.1,?_⟩
    exact (eq_div_iff hτ.ne').mpr (by simpa only [time,zero_add,mul_comm] using hShiftTime s)
  · intro z hz
    have hUIP:(∫v in 0..z,|UP 1 (time 0 τ v)|)≤∫v in 0..Sf,|UP 1 (time 0 τ v)|:=
      intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2 (by filter_upwards [] with v;exact abs_nonneg _) hFullI
    have hVIP:(∫v in 0..z,|VP 1 (time 0 τ v)|)≤∫v in 0..Sf,|VP 1 (time 0 τ v)|:=
      intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2 (by filter_upwards [] with v;exact abs_nonneg _) hStableI
    exact ((hRaw.2.2.2.2.2 z hz).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hUIP.trans hFullU) hVIP) le_rfl)
        ((by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant)) le_rfl) le_rfl))

end EulerLean.Patch.HierarchySourceCurrentWeightedDefectC1
