import EulerLean.Patch.HierarchyQuietSelectedStableRateC1
import EulerLean.Foundation.FinitePositiveMaximumDini
import EulerLean.Scales.HierarchyNeutralTailClock
/-!
# Same selected graph-only finite maximum on the original source clock

Source printed21--22,46--48,52. All component rows use the SAME Phi/G;
the common coefficient preserves tau_n/tau_(n-1), and BOTH own current
tails and genuine nth-source shape/variance remain. Original transports
derive all first/square moments before variance positivity.
This is a graph-only maximum slope, not the full coordinate inequality.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedLowerGraphMaximumC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
private theorem scaled_common_bound {ι:Type*} [Fintype ι] (f:ι→ℝ→ℝ)
    (t R τ:ℝ) (hR:0≤R) (hτ:0<τ)
    (hRow:∀i:ι,∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,τ*(f i (t+h)-f i t)/h≤R+ε):
    let M:=fun u:ℝ=>((Finset.univ.sup (fun i:ι=>Real.toNNReal (f i u)):NNReal):ℝ)
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,τ*(M (t+h)-M t)/h≤R+ε:=by
  have hUnscaled:∀i:ι,∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (f i (t+h)-f i t)/h≤R/τ+ε:=by
    intro i ε hε
    filter_upwards [hRow i (τ*ε) (mul_pos hτ hε)] with h hh
    have hs:τ*((f i (t+h)-f i t)/h)≤R+τ*ε:=by
      simpa only [mul_div_assoc] using hh
    apply (mul_le_mul_iff_left₀ hτ).mp
    calc
      _=τ*((f i (t+h)-f i t)/h):=mul_comm _ _
      _≤R+τ*ε:=hs
      _=(R/τ+ε)*τ:=by field_simp
  have hMax:=FinitePositiveMaximumDini.common_bound f t (R/τ) (div_nonneg hR hτ.le) hUnscaled
  dsimp only at hMax ⊢
  intro ε hε
  filter_upwards [hMax (ε/τ) (div_pos hε hτ)] with h hh
  have hs:=mul_le_mul_of_nonneg_left hh hτ.le
  calc
    _=τ*(((((Finset.univ.sup (fun i:ι=>Real.toNNReal (f i (t+h))):NNReal):ℝ))-
      (((Finset.univ.sup (fun i:ι=>Real.toNNReal (f i t)):NNReal):ℝ)))/h):=by rw [mul_div_assoc]
    _≤τ*(R/τ+ε/τ):=hs
    _=R+ε:=by field_simp

private def component (q L T κ Λ τStar:ℝ) {n:ℕ}
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ) (ki:Fin n×Fin 4) (u:ℝ):ℝ:=
  let τ:=Scales.tau q L ki.1
  let Hk:=min (T/τ) τStar
  let modes:=fun s=>coefficients (weight (κ/4) 1)
    (G ki.1 ki.2 0 (s/(Scales.eta q L ki.1)^2)-
     G ki.1 ki.2 1 (s/(Scales.eta q L ki.1)^2))
  WienerTerminalDini.terminalNorm κ Λ (κ/2) Hk 1 modes (u/τ)

private def tail (q L:ℝ) (N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ) (t:ℝ) (h:Fin 2):ℝ:=
  let b:=fun j l=>center (μ h j l t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ω:=fun j=>ClusterEnergy.vorticity
    (fun l=>Scales.Gamma q L j*ConfigurationField.strength l) (fun l=>μ h j l t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑l:Fin 4,variance (μ h j l t)
  16*(Scales.tau q L n/(Scales.R L n)^3)*
      (∑j∈Finset.Ico (n+1) (N h+1),‖I j‖)+
    96*(Scales.tau q L n/(Scales.R L n)^4)*
      (∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*B j)

private def forcing (q L:ℝ) (N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ) (t:ℝ):ℝ:=
  16*Scales.positionRatio q L n^3*
      HierarchyNthSourceGradientClock.shapeDifference q L n (μ 0 n · t) (μ 1 n · t)+
    1408*Scales.eta q L n^2*
      HierarchyNthSourceGradientClock.varianceFactor q L n (μ 0 n · t) (μ 1 n · t)+
    tail q L N μ n t 0+tail q L N μ n t 1

private def coefficient (q L σObs:ℝ) (n:ℕ):ℝ:=
  (1+768/σObs^3+67584/σObs^4)*(Scales.tau q L n/Scales.tau q L (n-1))+
    22528*Scales.tau q L n*Scales.h L^Scales.beta q

private theorem coefficient_le {q L σObs:ℝ} (hq:3≤q) (hL:0≤L) (hObs:0<σObs)
    {n:ℕ} (k:Fin n):
    (1+768/σObs^3+67584/σObs^4)*(Scales.tau q L n/Scales.tau q L k)+
      22528*Scales.tau q L n*Scales.h L^Scales.beta q≤coefficient q L σObs n:=by
  have hRatio:Scales.tau q L n/Scales.tau q L k≤
      Scales.tau q L n/Scales.tau q L (n-1):=
    div_le_div_of_nonneg_left (Scales.tau_pos q L n).le (Scales.tau_pos q L (n-1))
      (Scales.HierarchyNeutralTailClock.tau_le hq hL (Nat.le_pred_of_lt k.isLt))
  have hPositive:0≤1+768/σObs^3+67584/σObs^4:=by positivity
  dsimp only [coefficient]
  exact add_le_add (mul_le_mul_of_nonneg_left hRatio hPositive) le_rfl

private theorem forcing_nonneg {q L:ℝ} {N:Fin 2→ℕ}
    {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} (n:ℕ) (t:ℝ)
    (hVar:∀h j l,0≤variance (μ h j l t)):0≤forcing q L N μ n t:=by
  have hQ:0≤HierarchyNthSourceGradientClock.shapeDifference q L n (μ 0 n · t) (μ 1 n · t):=
    div_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _) (Scales.d_pos q L n).le
  have hV:0≤HierarchyNthSourceGradientClock.varianceFactor q L n (μ 0 n · t) (μ 1 n · t):=
    div_nonneg (add_nonneg (Finset.sum_nonneg fun i _=>hVar 0 n i)
      (Finset.sum_nonneg fun i _=>hVar 1 n i)) (sq_nonneg _)
  have hTail (h:Fin 2):0≤tail q L N μ n t h:=by
    dsimp only [tail]
    have hB (j:ℕ):0≤
        ‖GeneralPairs.d₁ (fun l=>center (μ h j l t))‖*
          (‖GeneralPairs.m₁ (fun l=>center (μ h j l t))-
            Vortex.centroid (center (μ h j 0 t)) (center (μ h j 1 t))
              (center (μ h j 2 t)) (center (μ h j 3 t))‖+
            ‖GeneralPairs.d₁ (fun l=>center (μ h j l t))‖)+
        ‖GeneralPairs.d₂ (fun l=>center (μ h j l t))‖*
          (‖GeneralPairs.m₂ (fun l=>center (μ h j l t))-
            Vortex.centroid (center (μ h j 0 t)) (center (μ h j 1 t))
              (center (μ h j 2 t)) (center (μ h j 3 t))‖+
            ‖GeneralPairs.d₂ (fun l=>center (μ h j l t))‖)+
        ∑l:Fin 4,variance (μ h j l t):=
      add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        (Finset.sum_nonneg fun l _=>hVar h j l)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Scales.tau_pos q L n).le
        (pow_pos (Scales.R_pos L n) 3).le)) (Finset.sum_nonneg fun j _=>norm_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Scales.tau_pos q L n).le (pow_pos (Scales.R_pos L n) 4).le))
        (Finset.sum_nonneg fun j _=>mul_nonneg (Scales.Gamma_pos q L j).le (hB j)))
  dsimp only [forcing]
  have hp:0<Scales.positionRatio q L n:=Scales.positionRatio_pos q L n
  exact add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (by positivity) hQ) (mul_nonneg (by positivity) hV))
    (hTail 0)) (hTail 1)

private theorem actual_maximum {q L T κ Λ σObs τStar C Cy:ℝ}
    (hq:3≤q) (hL:0≤L) (hObs:0<σObs) (hC:0≤C) (hCy:0≤Cy)
    {n:ℕ} {N:Fin 2→ℕ} {μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ}
    {Φ:Fin (n+1)→Fin 2→ℝ→ℝ} {G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ}
    (hSlope:GraphSlopeData q L T κ Λ σObs τStar C Cy N μ n Φ G)
    (hVar:∀t∈Icc (0:ℝ) T,∀h j l,0≤variance (μ h j l t)):
    ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
      let M:=fun u:ℝ=>((Finset.univ.sup fun ki:Fin n×Fin 4=>
        Real.toNNReal (component q L T κ Λ τStar G ki u):NNReal):ℝ)
      ∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,Scales.tau q L n*(M (t+h)-M t)/h≤
        C*(coefficient q L σObs n*((5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t)+
          forcing q L N μ n t)+e:=by
  intro t ht hNative
  have hE:0≤coordinateMaximum q L κ Λ μ n Φ G t:=NNReal.coe_nonneg _
  have hPay:0≤(5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t:=
    mul_nonneg (by positivity) hE
  have hCoefficient:0≤coefficient q L σObs n:=by
    dsimp only [coefficient]
    have hτ:=Scales.tau_pos q L n
    have hτprev:=Scales.tau_pos q L (n-1)
    have hh:=Real.rpow_pos_of_pos (Scales.h_pos L) (Scales.beta q)
    positivity
  have hR:0≤C*(coefficient q L σObs n*((5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t)+
      forcing q L N μ n t):=
    mul_nonneg hC (add_nonneg (mul_nonneg hCoefficient hPay) (forcing_nonneg n t (hVar t ht)))
  apply scaled_common_bound (component q L T κ Λ τStar G) t _ (Scales.tau q L n)
    hR (Scales.tau_pos q L n)
  intro ki e he
  have hTerm:=mul_le_mul_of_nonneg_right (coefficient_le hq hL hObs ki.1) hPay
  filter_upwards [hSlope t ht hNative ki.1 ki.2 e he] with h hh
  apply hh.trans
  have hRegroup:C*(coefficient q L σObs n*((5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t)+
      forcing q L N μ n t)+e=
      C*(coefficient q L σObs n*((5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t)+
        16*Scales.positionRatio q L n^3*
          HierarchyNthSourceGradientClock.shapeDifference q L n (μ 0 n · t) (μ 1 n · t)+
        1408*Scales.eta q L n^2*
          HierarchyNthSourceGradientClock.varianceFactor q L n (μ 0 n · t) (μ 1 n · t)+
        tail q L N μ n t 0+tail q L N μ n t 1)+e:=by
    simp only [forcing,add_assoc]
  rw [hRegroup]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hC
  exact add_le_add (add_le_add (add_le_add (add_le_add hTerm le_rfl) le_rfl) le_rfl) le_rfl


/-- OUTPUT only: genuine moments and graph-only finite-maximum right slope. -/
def GraphMaximumSlopeData (q L T κ Λ σObs τStar C Cy:ℝ) (N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  (∀j≤N 0,HierarchyQuietSelectedCurrentConcentrationC1.CurrentMomentData q L T j μ) ∧
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
      let M:=fun u:ℝ=>((Finset.univ.sup fun ki:Fin n×Fin 4=>
        Real.toNNReal (component q L T κ Λ τStar G ki u):NNReal):ℝ)
      ∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,Scales.tau q L n*(M (t+h)-M t)/h≤
        C*(coefficient q L σObs n*((5+4*Cy)*coordinateMaximum q L κ Λ μ n Φ G t)+
          forcing q L N μ n t)+e

/-- OUTPUT only: all previous rows and the new slopes share THESE Phi/G. -/
def SelectedLowerGraphMaximumCapability (Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G

private theorem strengthen {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet:ℝ}
    (hq:3≤q) (hL:0≤L) (hδ:0<δ) (hCy:1≤Cy) (hCgraph:1≤Cgraph)
    (hQuiet:HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedLowerGraphSlopeCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedLowerGraphMaximumCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedLowerGraphMaximumCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hTransport (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ h k i=0:=by
    fin_cases h
    · exact ⟨hQP.1,hQP.2.2.2.2.2.1,fun k hk i=>⟨(hQP.2.2.2.2.2.2.1 k hk i).1,
        (hQP.2.2.2.2.2.2.1 k hk i).2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.1⟩,
        fun k hk i=>(hQP.2.2.2.2.2.2.2 k hk i).2⟩
    · exact ⟨hTP.1,hTP.2.2.2.2.2.1,fun k hk i=>⟨(hTP.2.2.2.2.2.2.1 k hk i).1,
        (hTP.2.2.2.2.2.2.1 k hk i).2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.1⟩,
        fun k hk i=>(hTP.2.2.2.2.2.2.2 k hk i).2⟩
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ h j i t x=0:=by
    fin_cases h
    · let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
      have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hQP.1 hQP.2.1 hQP.2.2.1 hQP.2.2.2.1
        (QuietHierarchyInitialCarrier.tag eQ p j) (QuietHierarchyInitialCarrier.initialTag q L B p j)
        (hQP.2.2.2.2.2.1 j)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hQData t (hTime t ht) k).2.2.1.le) i
    · have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hTP.1 hTP.2.1 hTP.2.2.1 hTP.2.2.2.1
        (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j)
        (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j) (hTP.2.2.2.2.2.1 j)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hMacro t ht j hj)) i
  have hMom (j:ℕ) (hj:j≤N):HierarchyQuietSelectedCurrentConcentrationC1.CurrentMomentData q L T j μ:=by
    intro h t ht i
    have hTop:MemLp (μ h j i t) ⊤ volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hTransport h).1
        ((hTransport h).2.1 j i) ((hTransport h).2.2.1 j hj i).2.1 t (hTime t ht)).1
    have hPos:=(ActiveTransportTransfer.properties_of_original_transport
      ((hTransport h).1.inverse_at t (hTime t ht)) ((hTransport h).2.1 j i t (hTime t ht))
      (memLp_one_iff_integrable.mp ((hTransport h).2.2.1 j hj i).1)
      ((hTransport h).2.2.1 j hj i).2.2).2.1
    exact SourceProbabilityMoments.centered_moment (Scales.d_pos q L j) hTop (hCarrier h t ht j hj i) hPos 2
  have hVar:∀t∈Icc (0:ℝ) T,∀h j l,0≤variance (μ h j l t):=by
    intro t ht h j l
    by_cases hj:j≤N
    · exact (hMom j hj h t ht l).2.2.2.2.2.2.1
    · rw [(hTransport h).2.2.2 j (Nat.lt_of_not_ge hj) l]
      simp only [variance,Pi.zero_apply,zero_mul,integral_zero,le_refl]
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2,hMom,
    actual_maximum hq hL (by norm_num) (by linarith only [hCgraph]) (by linarith only [hCy])
      hG.2.2.2.2 hVar⟩

private theorem forget {q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedLowerGraphMaximumCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedLowerGraphSlopeCapability Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedLowerGraphSlopeCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1⟩)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨CbStable,hCbStable,CshapePatch,hCshapePatch,Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,
    Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,hChooser⟩:=HierarchyQuietSelectedStableRateC1.exists_constants
      hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase
  refine ⟨CbStable,hCbStable,CshapePatch,hCshapePatch,Cshape,hCshape,Cy,hCy,CphaseLower,hCphaseLower,hCompare,
    Cproj,hCproj,Cp,hCp,Cchart,hCchart,Cpatch,hCpatch,
    ηGraph,hηGraph,τStar,hτStar,Λ,hΛ,Cgraph,hCgraph,J,hJ,hTime,
    Cupper,hCupper,Cupperproj,hCupperproj,Cscaled,hCscaled,Cquad,hCquad,Clinear,hClinear,
    Cres,hCres,Cphase,hCphase,sEnt,hEnt,ηQuiet,hηQuiet,hηQuiet1,Cquiet,hCquiet,hTechnical,hPatchPos,
    Rpair,hRp,hRrn,hRap,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,
    K,hK,a,ha,u,C₀,hC₀,hSelected,Cstar,hCstar,Ltop,hLtop,hLtop0,hUniform,
    Cr,hCr,Ccoef,hCcoef,?_⟩
  intro Lrequest
  obtain ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,hFamilies⟩:=hChooser Lrequest
  refine ⟨L,hL,hNumeric,hGeneric,hCost,hRem,hWidth,hCapability,hAux,hη,?_⟩
  intro N
  obtain ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,
    hLowerShape,hGraphSlope,hCurrentPatch,hQuietStable⟩:=hFamilies N
  have hNew:=strengthen hq (Scales.L_pos_of_log_eight_le hNumeric.1).le hδ hCy hCgraph
    hQuiet hTop.2.1 hGraphSlope
  exact ⟨eQ,pquiet,hQuiet,eT,hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,
    hResidual,hRelative,hGrowth,hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,
    hLowerShape,forget hNew,hCurrentPatch,hQuietStable,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedLowerGraphMaximumC1
