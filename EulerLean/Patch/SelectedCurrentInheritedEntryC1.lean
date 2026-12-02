import EulerLean.Patch.HierarchyQuietSelectedCurrentConcentrationC1
import EulerLean.Patch.HierarchySourceArcOutgoingInheritedDataUniformC1

/-! Actual inherited entry data on the SAME selected current prefix.
Printed23,(3.11);35--36;41--42;80--81. Original probability transport and
current macro carriers give physical/normalized moments and logarithmic
rows BEFORE inverse dilation. The literal current concentration constant
and the full original age t/tau are retained, with the ENTIRE old packet.
No level crossing, arc-smallness, new disk, phase, factory or stop removal.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedCurrentInheritedEntryHelper
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 LogEnergyIntegrability
open HierarchyQuietSelectedCurrentConcentrationC1
open HierarchySourceArcOutgoingInheritedDataUniformC1
open scoped ENNReal Topology

theorem selected_current_inherited_at
    {q L δ rn c C Cfr hStar sEnt tin S:ℝ} {n:ℕ}
    {Ω:Fin 2→ℝ→Plane→ℝ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {μ₀:Fin 4→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn 1
      (fun t=>canonicalVelocity (Ω 1 t)) X Y)
    (htr:∀i,Flow.ExactTransportOn 1 (μ 1 n i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    (hCurrent:CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ)
    (hT:0<tin+Scales.tau q L n*S) (hEnd:tin+Scales.tau q L n*S≤1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) (tin+Scales.tau q L n*S)) :
    CurrentConcentrationData q L δ rn c C Cfr hStar sEnt tin S n Ω μ ∧
      InheritedData q L n (μ 1 n) t C :=by
  refine ⟨hCurrent,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let a:=Scales.a q L n
  let T:=tin+τ*S
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have ha:0<a:=Scales.a_pos q L n
  have htOriginal:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hNative:t/τ∈Icc (0:ℝ) (T/τ):=
    ⟨div_nonneg ht.1 hτ.le,div_le_div_of_nonneg_right ht.2 hτ.le⟩
  have hTime:time 0 τ (t/τ)=t:=by
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hClock:time 0 (Scales.tau q L n) (t/τ)=t:=hTime
  have hActual:=hCurrent.2.2.2.2 hT
  have hCore:a/d=η:=by
    dsimp only [a,d,η,Scales.a]
    exact mul_div_cancel_left₀ _ hd.ne'
  have haEq:a=d*η:=rfl
  dsimp only [InheritedData]
  intro i
  let μnow:=μ 1 n i t
  let ρ:=density d 1 μnow
  let rad:=C*SupportScale.polynomialRadius η (t/τ)
  have hNow1:MemLp μnow 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (h1 i) t htOriginal).1
  have hNowTop:MemLp μnow ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i) (hTop i) t htOriginal).1
  have hProb:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htOriginal)
    (htr i t htOriginal) (memLp_one_iff_integrable.mp (h1 i)) (hpos i)
  have hMass:(∫x:Plane,μnow x)=1:=hProb.2.2.trans (hmass i)
  have hCarrier:=((hActual.2.2 t ht).2 i).1
  have hMom:=SourceCenteredCarrierScalingC1.properties (r:=rad) hd hNowTop hCarrier
  obtain ⟨hVP,hVN,hVE,hV0,_hVN0,h24P,h24N,h24E,h240,_h24N0⟩:=
    SourceProbabilityMoments.variance_and_twentyFourth hd hNowTop hCarrier hProb.2.1
  obtain ⟨hLP,hLN,hDP,hDN,hDE⟩:=
    SourceLogEnergyScaling.deficit_dilation hd ha hNow1 hNowTop hMass hCarrier
  have hDE0:deficit η ρ=deficit a μnow:=by
    rw [←hCore]
    exact hDE
  have hDN0:Integrable (fun z:Plane×Plane=>logKernel (z.1-z.2)*
      DiskDensity.density η z.1*DiskDensity.density η z.2) (volume.prod volume):=by
    simpa only [hCore] using hDN
  have hCi:=hActual.1.1 (t/τ) hNative i
  simp only [ClusterCorrectedTransport.centers,
    SourceNormalizationExteriorC1.components,hClock] at hCi
  have hBudgetN:variance ρ+deficit η ρ≤C*η^2:=hCi.2.2.1
  have hMomentN:(∫y:Plane,ρ y*‖y-center ρ‖^24)≤C*(η*(1+t/τ))^8:=
    hCi.2.2.2.2.2.1
  have hCancel2:d^2*(d⁻¹)^2=1:=by rw [←mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
  have hCancel24:d^24*(d⁻¹)^24=1:=by rw [←mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
  have hBudget:variance μnow+d^2*deficit a μnow≤C*a^2:=by
    calc
      _=d^2*(variance ρ+deficit η ρ):=by
        rw [hVE,hDE0,mul_add,←mul_assoc,hCancel2,one_mul]
      _≤d^2*(C*η^2):=mul_le_mul_of_nonneg_left hBudgetN (sq_nonneg d)
      _=C*a^2:=by rw [haEq];ring
  have hMoment:(∫x:Plane,μnow x*‖x-center μnow‖^24)≤C*d^24*(η*(1+t/τ))^8:=by
    calc
      _=d^24*(∫y:Plane,ρ y*‖y-center ρ‖^24):=by
        rw [h24E,←mul_assoc,hCancel24,one_mul]
      _≤d^24*(C*(η*(1+t/τ))^8):=
        mul_le_mul_of_nonneg_left hMomentN (pow_nonneg hd.le 24)
      _=C*d^24*(η*(1+t/τ))^8:=by ring
  have hCarrierN:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center ρ) rad→ρ y=0:=
    hCi.2.2.2.2.2.2.1
  have hCarrierP:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μnow) (d*rad)→μnow x=0:=
    hMom.2.2.2.mpr hCarrierN
  exact ⟨hMom.1,hMom.2.1,hMom.2.2.1,hVP,hVN,h24P,h24N,hLP,hLN,hDP,hDN0,hDE0,hV0,h240,
    hBudget,hMoment,hCarrierP⟩

end EulerLean.Patch.SelectedCurrentInheritedEntryHelper
