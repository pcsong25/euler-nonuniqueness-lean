import EulerLean.Patch.SelectedFinePhaseComparisonC1
import EulerLean.Patch.ReceiverTriangularAbsorption

/-! Quantitative collection of the SAME actual fine residual packets,
printed53–57. The original physical age and literal upper columns survive.
No final auxiliary supremum row or physical simultaneous stop is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverFineResidualPrice
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth Scales
open SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyNormalizedRemoteSplit
open SelectedFineTriangularWeightedRemainderHelper SelectedFinePhaseComparisonHelper
open WeightedWienerSpace CircularMultiplier TransportMoment ClusterCorrectedTransport
open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseComparisonC1
open SourceQuadraticShapeDifference
open scoped ENNReal Topology

private theorem collect {w Cq Cl Cp Cv alpha A eta evt Cy age H X xi Ef El upper R V : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hCq : 0 ≤ Cq)
    (hCp : 0 ≤ Cp) (hCv : 0 ≤ Cv) (hA : 0 ≤ A) (hEvt : 0 ≤ evt)
    (hXi0 : 0 ≤ xi) (hXi : xi ≤ X) (hEf : 0 ≤ Ef) (hAge : age ≤ H)
    (hVar : V ≤ 16*Cv)
    (hRow : R ≤ 2*Cq*(alpha^2*(evt*alpha^2*age*xi+xi^2)+evt*A*age*Ef)+
      Cl*(32*A*Ef+135168*A*(5+4*Cy)*El)+upper+Cp*eta^2*V) :
    w*R ≤ (2*Cq*alpha^2*(evt*alpha^2*H+X))*(w*xi)+
      (2*Cq*evt*A*H+32*Cl*A)*(w*Ef)+
      (135168*Cl*A*(5+4*Cy))*(w*El)+w*upper+16*Cp*Cv*eta^2 := by
  have hQ := mul_le_mul_of_nonneg_left hXi
    (by positivity : 0 ≤ 2*Cq*alpha^2*w*xi)
  have hT1 := mul_le_mul_of_nonneg_left hAge
    (by positivity : 0 ≤ 2*Cq*alpha^2*evt*alpha^2*w*xi)
  have hT2 := mul_le_mul_of_nonneg_left hAge
    (by positivity : 0 ≤ 2*Cq*evt*A*w*Ef)
  have hV := mul_le_mul_of_nonneg_left hVar
    (by positivity : 0 ≤ Cp*eta^2*w)
  have hW := mul_le_mul_of_nonneg_left hw1
    (by positivity : 0 ≤ 16*Cp*Cv*eta^2)
  have hR := mul_le_mul_of_nonneg_left hRow hw
  nlinarith only [hQ,hT1,hT2,hV,hW,hR]

def shapeTerms (q L t:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) : SourceShapeProjection.Shape × SourceShapeProjection.Shape :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let Rq:=coordinateError (p 1)-coordinateError (p 0)
  let Rl:=SourceShapeProjection.projected (p 1) (Hl 1)-SourceShapeProjection.projected (p 0) (Hl 0)
  let Ru:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let R:=Rq+Rl+Ru+Rp
  (R,Ru)

def phaseTerms (q L t:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) : ℝ × ℝ :=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h age 0) (y h age 1) (y h age 2) (y h age 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let e:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) age i
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) age (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) age (m h)
  let Rq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Rl:=SourcePhaseProjection.projected (p 1) (Hl 1)-SourcePhaseProjection.projected (p 0) (Hl 0)
  let Ru:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Rp:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  (Rq+Rl+Ru+Rp,Ru)


/-- Separate weighted impulse, fine parameter, coarse maximum and upper prices. -/
def price (w Cq Cl Cp Cv alpha A eta evt Cy H X xi Ef El upper : ℝ) : ℝ :=
  (2*Cq*alpha^2*(evt*alpha^2*H+X))*(w*xi)+
    (2*Cq*evt*A*H+32*Cl*A)*(w*Ef)+
    (135168*Cl*A*(5+4*Cy))*(w*El)+w*upper+16*Cp*Cv*eta^2

private theorem shape_price
    {Cf CqShape Cshape Cevt Cy q L κ Λ t w H X Cv : ℝ} {n N : ℕ}
    (hCf : 0 ≤ Cf) (hCq : 0 ≤ CqShape)
    (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hData : FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G)
    (hw : w ∈ Icc (0:ℝ) 1) (hAge : t/tau q L n ≤ H)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hXi : ‖(positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖ ≤ X) :
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    w*‖(shapeTerms q L t n N Ω μ Φ).1‖ ≤
      price w CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
        (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X
        ‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖
        ‖p 1-p 0‖ (coordinateMaximum q L κ Λ μ n Φ G t) ‖(shapeTerms q L t n N Ω μ Φ).2‖ := by
  dsimp only
  have hV : HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i => μ 0 n i t) (fun i => μ 1 n i t) ≤ 16*Cv := by
    unfold HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  apply collect hw.1 hw.2 hCq (by positivity) hCv
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) hEvt
    (norm_nonneg _) hXi (norm_nonneg _) hAge hV
  exact hData.2.2.2.2

private theorem phase_price
    {CqPhase CphaseLower Cevt Cy q L κ Λ t w H X Cv : ℝ} {n N : ℕ}
    (hCq : 0 ≤ CqPhase)
    (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hData : FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G)
    (hw : w ∈ Icc (0:ℝ) 1) (hAge : t/tau q L n ≤ H)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hXi : ‖(positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖ ≤ X) :
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    w*|(phaseTerms q L t n N Ω μ Φ).1| ≤
      price w CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
        (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X
        ‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖
        ‖p 1-p 0‖ (coordinateMaximum q L κ Λ μ n Φ G t) |(phaseTerms q L t n N Ω μ Φ).2| := by
  dsimp only
  have hV : HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i => μ 0 n i t) (fun i => μ 1 n i t) ≤ 16*Cv := by
    unfold HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  apply collect hw.1 hw.2 hCq (by positivity) hCv
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) hEvt
    (norm_nonneg _) hXi (norm_nonneg _) hAge hV
  exact hData.2.2.2.2


/-- The stable row's cross-force is proportional to the ACTUAL quiet V.
No smallness of the other row's phase/shape derivative is asserted. -/
private theorem stable_force {w v bu ba du da rv bound : ℝ}
    (hw : 0 ≤ w) (hR : w*|rv| ≤ bound) :
    w*|-v*(bu*du+ba*da)+rv| ≤
      |v| *(|bu| *(w*|du|)+|ba| *(w*|da|))+bound := by
  have h1 := mul_le_mul_of_nonneg_left (abs_add_le (-v*(bu*du+ba*da)) rv) hw
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (bu*du) (ba*da))
    (mul_nonneg hw (abs_nonneg v))
  simp only [abs_mul,abs_neg] at h1 h2
  nlinarith only [h1,h2,hR]

/-- The genuine phase row keeps its order-one dependence on all three
actual shape components; only the later reverse feedback is small. -/
private theorem phase_force {w ga gu gv da du dv r bound : ℝ}
    (hw : 0 ≤ w) (hR : w*|r| ≤ bound) :
    w*|ga*da+gu*du+gv*dv+r| ≤
      |ga| *(w*|da|)+|gu| *(w*|du|)+|gv| *(w*|dv|)+bound := by
  have h1 := mul_le_mul_of_nonneg_left (abs_add_le (ga*da+gu*du+gv*dv) r) hw
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (ga*da+gu*du) (gv*dv)) hw
  have h3 := mul_le_mul_of_nonneg_left (abs_add_le (ga*da) (gu*du)) hw
  simp only [abs_mul] at h1 h2 h3
  nlinarith only [h1,h2,h3,hR]


/-- The actual original integrating factor obeys the numerical weight stop
internally, from its true L1 rate. No weighted inequality is incoming. -/
private theorem weight_bounds {a : ℝ → ℝ} {S lam s : ℝ}
    (hS : 0 ≤ S) (hlam : 0 < lam)
    (ha : IntegrableOn a (Icc (0:ℝ) S))
    (hRate : ∀ᵐ z ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ a z)
    (hs : s ∈ Icc (0:ℝ) S) :
    CurrentWeightedDifferenceIntegral.weight a s ∈ Icc (0:ℝ) 1 := by
  have hh := ReceiverTriangularAbsorption.original_weight_ratio hS ha hRate ⟨le_rfl,hS⟩ hs hs.1
  simp only [CurrentWeightedDifferenceIntegral.weight,intervalIntegral.integral_same,neg_zero,
    Real.exp_zero,div_one,sub_zero] at hh
  exact ⟨(Real.exp_pos _).le,hh.trans (Real.exp_le_one_iff.mpr
    (by nlinarith only [hlam,hs.1]))⟩

/-- The SAME actual signed fine jets and residual packets supply weighted
stable/action/phase force prices. All original-history packets are retained
FIRST. The upper columns remain literal, and the impulse stop is explicit. -/
theorem signed_query
    {Cf CqShape Cshape CqPhase CphaseLower Cevt Cy q L κ Λ t tinObs sObs w H X Cv : ℝ}
    {n N : ℕ}
    (hCf : 0 ≤ Cf) (hCqS : 0 ≤ CqShape) (hCqP : 0 ≤ CqPhase)
    (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hTri : SelectedFineTriangularComparisonHelper.FineTriangularData q L 0 t tinObs sObs n N Ω μ Φ)
    (hJet : FinePhaseJetData q L t tinObs sObs n N Ω μ Φ)
    (hShape : FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G)
    (hPhase : FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G)
    (hw : w ∈ Icc (0:ℝ) 1) (hAge : t/tau q L n ≤ H)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hXi : ‖(positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖ ≤ X) :
    SelectedFineTriangularComparisonHelper.FineTriangularData q L 0 t tinObs sObs n N Ω μ Φ ∧
    FinePhaseJetData q L t tinObs sObs n N Ω μ Φ ∧
    FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let DA := (p 1).1.1-(p 0).1.1
    let DU := (p 1).1.2.1-(p 0).1.2.1
    let DV := (p 1).1.2.2-(p 0).1.2.2
    let xi := ‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖
    let Ef := ‖p 1-p 0‖
    let El := coordinateMaximum q L κ Λ μ n Φ G t
    let RS := (shapeTerms q L t n N Ω μ Φ).1
    let RP := (phaseTerms q L t n N Ω μ Φ).1
    let PS := price w CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi Ef El
      ‖(shapeTerms q L t n N Ω μ Φ).2‖
    let PP := price w CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi Ef El
      |(phaseTerms q L t n N Ω μ Φ).2|
    w*|RS.1| ≤ PS ∧
    w*|-(p 0).1.2.2*(SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*DU+
      SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*DA)+RS.2.2| ≤
      |(p 0).1.2.2| *(|SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1| *(w*|DU|)+
        |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1| *(w*|DA|))+PS ∧
    w*|SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*DA+
      SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*DU+
      SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*DV+RP| ≤
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1| *(w*|DA|)+
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1| *(w*|DU|)+
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| *(w*|DV|)+PP := by
  refine ⟨hTri,hJet,hShape,hPhase,?_⟩
  dsimp only
  have hS := shape_price hCf hCqS hEvt hCv Ω μ Φ G hShape hw hAge hVar hXi
  have hP := phase_price hCqP hEvt hCv Ω μ Φ G hPhase hw hAge hVar hXi
  have hA : |(shapeTerms q L t n N Ω μ Φ).1.1| ≤ ‖(shapeTerms q L t n N Ω μ Φ).1‖ :=
    by simpa only [Real.norm_eq_abs] using norm_fst_le (shapeTerms q L t n N Ω μ Φ).1
  have hV : |(shapeTerms q L t n N Ω μ Φ).1.2.2| ≤ ‖(shapeTerms q L t n N Ω μ Φ).1‖ :=
    by simpa only [Real.norm_eq_abs] using
      (norm_snd_le (shapeTerms q L t n N Ω μ Φ).1.2).trans
        (norm_snd_le (shapeTerms q L t n N Ω μ Φ).1)
  exact ⟨(mul_le_mul_of_nonneg_left hA hw.1).trans hS,
    stable_force hw.1 ((mul_le_mul_of_nonneg_left hV hw.1).trans hS),phase_force hw.1 hP⟩


/-- Actual old factory OUTPUTS supply both signed differential packets and
all weighted source prices at the same physical query. The original weight
bound is derived internally. This does not assert coherent stopped coverage
or the remaining upper/impulse/coarse supremum suppliers. -/
theorem at_query
    {Cf Ccentral CqShape Cshape CqPhase CphaseLower Ccompare Cscaled Cevt Cy
      q L T κ Λ τStar r t tinObs sObs H X Cv S lam : ℝ} {n N : ℕ} {aRate : ℝ → ℝ}
    (hCf : 0 < Cf) (hJac : ShapeJacobianBounds Cf)
    (hCqS : 0 ≤ CqShape) (hCqP : 0 ≤ CqPhase) (hL : 0 ≤ L)
    (hEvt : 0 ≤ Cevt) (hCv : 0 ≤ Cv)
    (hStatic : CoarseInternalQuadraticCapability Ccentral CqShape CqPhase) (hn : n ≤ N)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hScaled : ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (hLower : ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G)
    (hPatch : ActualFinePatchSizeData q L r t n Ω μ)
    (ht : t ∈ Ioo (0:ℝ) T) (hObs : time tinObs (tau q L n) sObs=t)
    (hClock : ∀ j : Fin n, t/tau q L j ≤ τStar)
    (hParam : ∀ h : Fin 2,
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16 ∧
      CenteredChart.axesCLM (fun i => center (density (d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hS : 0 ≤ S) (hlam : 0 < lam) (hs : sObs ∈ Icc (0:ℝ) S)
    (ha : IntegrableOn aRate (Icc (0:ℝ) S))
    (hRate : ∀ᵐ z ∂((volume:Measure ℝ).restrict (Ioo 0 S)),lam/2 ≤ aRate z)
    (hAge : t/tau q L n ≤ H)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hXi : ‖(positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2)‖ ≤ X) :
    ShapeJacobianBounds Cf ∧ ActualParameterJetsData q L T n N Ω μ Φ ∧
    ScaledQueryData q L 0 (T/tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    ActualLowerShapeData q L T κ Λ τStar Cy Cshape μ n Φ G ∧
    ActualCoordinateData q L T κ Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
    ActualFinePatchSizeData q L r t n Ω μ ∧
    SelectedFineTriangularComparisonHelper.FineTriangularData q L T t tinObs sObs n N Ω μ Φ ∧
    FinePhaseJetData q L t tinObs sObs n N Ω μ Φ ∧
    FineWeightedRemainderData Cf CqShape Cshape Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    FinePhaseRemainderData CqPhase CphaseLower Cevt Cy q L κ Λ t n N Ω μ Φ G ∧
    let p := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let DA := (p 1).1.1-(p 0).1.1
    let DU := (p 1).1.2.1-(p 0).1.2.1
    let DV := (p 1).1.2.2-(p 0).1.2.2
    let xi := ‖(positionRatio q L n)⁻¹ • ((p 1).2.2-(p 0).2.2)‖
    let Ef := ‖p 1-p 0‖
    let El := coordinateMaximum q L κ Λ μ n Φ G t
    let RS := (shapeTerms q L t n N Ω μ Φ).1
    let RP := (phaseTerms q L t n N Ω μ Φ).1
    let PS := price (CurrentWeightedDifferenceIntegral.weight aRate sObs) CqShape Cshape (8448*(Cf*‖CenteredChart.axesCLM‖)) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi Ef El
      ‖(shapeTerms q L t n N Ω μ Φ).2‖
    let PP := price (CurrentWeightedDifferenceIntegral.weight aRate sObs) CqPhase CphaseLower (33792*‖CenteredChart.axesCLM‖) Cv
      (positionRatio q L n) (tau q L n*h L^beta q) (eta q L n) Cevt Cy H X xi Ef El
      |(phaseTerms q L t n N Ω μ Φ).2|
    (CurrentWeightedDifferenceIntegral.weight aRate sObs)*|RS.1| ≤ PS ∧
    (CurrentWeightedDifferenceIntegral.weight aRate sObs)*|-(p 0).1.2.2*(SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*DU+
      SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*DA)+RS.2.2| ≤
      |(p 0).1.2.2| *(|SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1| *((CurrentWeightedDifferenceIntegral.weight aRate sObs)*|DU|)+
        |SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1| *((CurrentWeightedDifferenceIntegral.weight aRate sObs)*|DA|))+PS ∧
    (CurrentWeightedDifferenceIntegral.weight aRate sObs)*|SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*DA+
      SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*DU+
      SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*DV+RP| ≤
      |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1| *((CurrentWeightedDifferenceIntegral.weight aRate sObs)*|DA|)+
      |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1| *((CurrentWeightedDifferenceIntegral.weight aRate sObs)*|DU|)+
      |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1| *((CurrentWeightedDifferenceIntegral.weight aRate sObs)*|DV|)+PP := by
  obtain ⟨hJac',hJets',hScaled',hLower',hPatch',hTri,hShape⟩ :=
    weighted_remainder_at hCf hJac hCqS hL hStatic hn Ω μ Φ G
      hJets hScaled hLower hPatch ht hObs hClock hParam
  obtain ⟨_,_,_,hActual',_,hJet,hPhase⟩ :=
    fine_phase_comparison_at hCqP hL hStatic hn Ω μ Φ G
      hJets hScaled hLower hActual hPatch ht hObs hClock hParam
  exact ⟨hJac',hJets',hScaled',hLower',hActual',hPatch',
    signed_query hCf.le hCqS hCqP hEvt hCv Ω μ Φ G hTri hJet hShape hPhase
      (weight_bounds hS hlam ha hRate hs) hAge hVar hXi⟩

end EulerLean.Patch.ReceiverFineResidualPrice
