import EulerLean.Patch.SelectedFinePhaseComparisonC1
import EulerLean.Patch.HierarchyUpperShapeProjectionC1
import EulerLean.Patch.SelectedProvisionalVarianceFactorC1

/-! SAME-query upper projection consumer. Constants are fixed first;
actual current neutral-tail moments and BOTH original Taylor packets survive.
No new family, phase, threshold, desired epsilon envelope or stage is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineOwnUpperRemainder
open Set MeasureTheory Euler Vortex ConfigurationField FullChartSmooth
open CorrectedEnergyStatic CanonicalSpatialRescaling ClusterCorrectedTransport
open TransportMoment SourceNormalizationJetsC1 HierarchyNormalizedRemoteSplit
open SelectedFineUpperOffsetAffineHelper HierarchyQuietSelectedLowerCoordinateC1
open WeightedWienerSpace CircularMultiplier SourceQuadraticShapeDifference SourceQuadraticOffsetDifference
open scoped ENNReal Topology

private theorem upper_remainders_at : ∃Cs:ℝ,0<Cs ∧ ∃Cp:ℝ,0<Cp ∧
    ∀(q L δ t:ℝ)(n N:ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Z:Fin 2→Plane)(Φ:Fin 2→ℝ→ℝ),
    FineUpperOffsetData q L δ n (fun _=>N) μ t Z Φ →
    (∀h:Fin 2,(actualParameters q L (μ h) n (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ h) t).2.2‖≤1/16) →
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let R:=Scales.R L n
    let age:=t/τ
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
    let y:=fun h i=>centers (ν h) i age
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let p:=fun h=>actualParameters q L (μ h) n (Φ h) t
    let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
    let b:=fun h j i=>center (μ h j i t)
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
    let I:=fun h j=>∫x:Plane,ω h j x • x
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let M1:=fun h=>16*(τ/R^3)*(∑j∈J,‖I h j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B h j)
    FineUpperOffsetData q L δ n (fun _=>N) μ t Z Φ ∧
    (∀h,‖SourceShapeProjection.projected (p h) (Hu h)‖≤Cs*M1 h ∧
      |SourcePhaseProjection.projected (p h) (Hu h)|≤Cp*M1 h) ∧
    ‖SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)‖≤Cs*(M1 1+M1 0) ∧
    |SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)|≤Cp*(M1 1+M1 0):=by
  obtain ⟨Cs,hCs,hShape⟩:=SourceShapeProjection.exists_bound
  obtain ⟨Cp,hCp,hPhase⟩:=SourcePhaseProjection.exists_bound
  refine ⟨Cs,hCs,Cp,hCp,?_⟩
  intro q L δ t n N μ Z Φ hUpper hParam
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let age:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i age
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ h) t
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J,‖I h j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J,‖I h j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B h j)
  let U:=fun h=>upper q L N n strength (μ h) t
  let H:=fun (h:Fin 2)(z:Plane)=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ age=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hCenter (h:Fin 2) (i:Fin 4):y h i=center (density d 1 (μ h n i t)):=by
    change center (density d 1 (μ h n i (time 0 τ age)))=_
    rw [hTime]
  have hHu (h:Fin 2):Hu h=H h:=by
    simpa only [Hu,m,hCenter] using (hUpper.2.2.2.2.2.1 h)
  have hBound (h:Fin 2):‖SourceShapeProjection.projected (p h) (Hu h)‖≤Cs*M1 h ∧
      |SourcePhaseProjection.projected (p h) (Hu h)|≤Cp*M1 h:=by
    have hTaylor:TaylorCore d τ R (M1 h) (M2 h) (U h) (c h n):=
      (hUpper.1 h).2.2.2.2.2.2.2.1
    have hRows:=hTaylor.2.2.2
    have hHD (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):DifferentiableAt ℝ (H h) z:=
      (hRows z hz).1.differentiableAt
    have hHM (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ (H h) z‖≤M1 h:=
      (hRows z hz).2.2.1
    have hS:=hShape (p h) (p h) (H h) (0:Plane→Plane) (M1 h) (M1 h)
      (hParam h).1 (hParam h).1 (hParam h).2 (hParam h).2 hHD hHM
      (by simpa only [sub_zero] using hHD) (by simpa only [sub_zero] using hHM)
    have hP:=hPhase (p h) (p h) (H h) (0:Plane→Plane) (M1 h) (M1 h)
      (hParam h).1 (hParam h).1 (hParam h).2 (hParam h).2 hHD hHM
      (by simpa only [sub_zero] using hHD) (by simpa only [sub_zero] using hHM)
    have hSZero:SourceShapeProjection.projected (p h) (0:Plane→Plane)=0:=
      SourceShapeProjection.projected_constant (p h) 0
    have hPZero:SourcePhaseProjection.projected (p h) (0:Plane→Plane)=0:=by
      change SourcePhaseProjection.angular (inverseTuple (p h)) (CenteredChart.axesCLM (0:Configuration))=0
      rw [map_zero]
      simp only [SourcePhaseProjection.angular,Prod.fst_zero,Prod.snd_zero,zero_div,Complex.zero_im,add_zero]
    rw [hHu]
    exact ⟨by simpa only [sub_self,norm_zero,mul_zero,zero_add,hSZero,sub_zero] using hS,
      by simpa only [sub_self,norm_zero,mul_zero,zero_add,hPZero,sub_zero] using hP⟩
  refine ⟨hUpper,hBound,?_,?_⟩
  · exact ((norm_sub_le _ _).trans (add_le_add (hBound 1).1 (hBound 0).1)).trans_eq (by ring)
  · exact ((abs_sub _ _).trans (add_le_add (hBound 1).2 (hBound 0).2)).trans_eq (by ring)


/-- SAME actual selected histories. The explicit triggered8C stop is used only
for the honest provisional16C patch payment, never discharged here. -/
theorem same_selected_upper_remainder_at : ∃Cs:ℝ,0<Cs ∧ ∃Cp:ℝ,0<Cp ∧
    ∀(q L B δ rn C Cf CqShape Cshape CqPhase CphaseLower Cevt Cy κ Λ:ℝ)
      (N:ℕ)(hq0:1<q)
      (eQ:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
        LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p))
      (pquiet:QuietHierarchyEulerParameterFamily.Parameters q L B N)(u:ℝ→VortexState)
      (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)),
    HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn C N eQ pquiet →
    ∀(ψ:ℝ)(n:Fin (N+1))(t:ℝ),t∈Icc (0:ℝ) 1 →
    (∑i:Fin 4,variance (TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ n i t))≤
      8*C*(Scales.a q L n)^2 →
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ pquiet).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    ∀(Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ)(G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ),0≤Cf →
    SelectedFineTriangularWeightedRemainderHelper.FineWeightedRemainderData
      Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G →
    SelectedFinePhaseComparisonHelper.FinePhaseRemainderData
      CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G →
    FineUpperOffsetData q L δ n (fun _=>N) μ t
      (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t) (fun h=>Φ (Fin.last (n:ℕ)) h) →
    (∀h:Fin 2,(actualParameters q L (μ h) n (Φ (Fin.last (n:ℕ)) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last (n:ℕ)) h) t).2.2‖≤1/16) →
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let age:=t/τ
    let α:=Scales.positionRatio q L n
    let η:=Scales.eta q L n
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
    let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
    let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let y:=fun h z i=>centers (ν h) i z
    let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
    let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last (n:ℕ)) h) t
    let e:=fun h i=>deriv (centroid (ν h i)) age-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
    let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
    let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
    let Rqs:=coordinateError (p 1)-coordinateError (p 0)
    let Rls:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
    let Rus:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
    let Rps:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
    let Rqp:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
    let Rlp:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
    let Rup:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
    let Rpp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
    let Ef:=‖p 1-p 0‖
    let El:=coordinateMaximum q L κ Λ μ n Φ G t
    let A:=τ*Scales.h L^Scales.beta q
    let Bn:=Cevt*α^2
    let ξ:=α⁻¹ • ((p 1).2.2-(p 0).2.2)
    let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let Fqs:=2*CqShape*(α^2*(Bn*age*‖ξ‖+‖ξ‖^2)+Cevt*A*age*Ef)
    let Fqp:=2*CqPhase*(α^2*(Bn*age*‖ξ‖+‖ξ‖^2)+Cevt*A*age*Ef)
    let Fls:=Cshape*(32*A*Ef+135168*A*(5+4*Cy)*El)
    let Flp:=CphaseLower*(32*A*Ef+135168*A*(5+4*Cy)*El)
    let R:=Scales.R L n
    let b:=fun h j i=>center (μ h j i t)
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
    let I:=fun h j=>∫x:Plane,ω h j x • x
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let J:=Finset.Ico ((n:ℕ)+1) (N+1)
    let M1:=fun h=>16*(τ/R^3)*(∑j∈J,‖I h j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B h j)
    SelectedFineTriangularWeightedRemainderHelper.FineWeightedRemainderData
      Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    SelectedFinePhaseComparisonHelper.FinePhaseRemainderData
      CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    FineUpperOffsetData q L δ n (fun _=>N) μ t
      (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t) (fun h=>Φ (Fin.last (n:ℕ)) h) ∧
    Vf<16*C ∧ ‖Rus‖≤Cs*(M1 1+M1 0) ∧ |Rup|≤Cp*(M1 1+M1 0) ∧
    ‖Rqs+Rls+Rus+Rps‖≤Fqs+Fls+Cs*(M1 1+M1 0)+135168*Cf*‖CenteredChart.axesCLM‖*C*η^2 ∧
    |Rqp+Rlp+Rup+Rpp|≤Fqp+Flp+Cp*(M1 1+M1 0)+540672*‖CenteredChart.axesCLM‖*C*η^2:=by
  obtain ⟨Cs,hCs,Cp,hCp,hUpperBound⟩:=upper_remainders_at
  refine ⟨Cs,hCs,Cp,hCp,?_⟩
  intro q L B δ rn C Cf CqShape Cshape CqPhase CphaseLower Cevt Cy κ Λ N hq0 eQ pquiet u eT
    hQuiet ψ n t ht hTrigger Ω μ Φ G hCf hShape hPhase hUpper hParam d τ age α η ν un Vn y m p e Hl Hu Rqs Rls Rus Rps Rqp Rlp Rup Rpp Ef El A Bn ξ Vf
    Fqs Fqp Fls Flp R b c ω I B J M1
  let Fps:=8448*(Cf*‖CenteredChart.axesCLM‖)*η^2*Vf
  let Fpp:=33792*‖CenteredChart.axesCLM‖*η^2*Vf
  have hV:Vf<16*C:=SelectedProvisionalVarianceFactor.variance_factor_lt hQuiet ψ n t ht hTrigger
  have hU:=hUpperBound q L δ t n N μ (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
    (fun h=>Φ (Fin.last (n:ℕ)) h) hUpper hParam
  have hUS:‖Rus‖≤Cs*(M1 1+M1 0):=hU.2.2.1
  have hUP:|Rup|≤Cp*(M1 1+M1 0):=hU.2.2.2
  have hSP:Fps≤135168*Cf*‖CenteredChart.axesCLM‖*C*η^2:=by
    calc
      _≤8448*(Cf*‖CenteredChart.axesCLM‖)*η^2*(16*C):=
        mul_le_mul_of_nonneg_left hV.le (by positivity)
      _=_:=by ring
  have hPP:Fpp≤540672*‖CenteredChart.axesCLM‖*C*η^2:=by
    calc
      _≤33792*‖CenteredChart.axesCLM‖*η^2*(16*C):=
        mul_le_mul_of_nonneg_left hV.le (by positivity)
      _=_:=by ring
  have hSFinal:‖Rqs+Rls+Rus+Rps‖≤Fqs+Fls+‖Rus‖+Fps:=hShape.2.2.2.2
  have hPFinal:|Rqp+Rlp+Rup+Rpp|≤Fqp+Flp+|Rup|+Fpp:=hPhase.2.2.2.2
  exact ⟨hShape,hPhase,hUpper,hV,hUS,hUP,
    hSFinal.trans (add_le_add (add_le_add le_rfl hUS) hSP),
    hPFinal.trans (add_le_add (add_le_add le_rfl hUP) hPP)⟩

end EulerLean.Patch.SelectedFineOwnUpperRemainder
