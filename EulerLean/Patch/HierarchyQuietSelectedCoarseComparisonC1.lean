import EulerLean.Patch.HierarchyQuietSelectedCommonProjectionsC1
import EulerLean.Vortex.SourceConfigurationDifference
import EulerLean.Vortex.SourceCoarseShapeRate
import EulerLean.Vortex.SourceQuadraticShapeDifference
import EulerLean.Patch.HierarchySourcePhaseResidualC1
import EulerLean.Patch.HierarchyCommonObserverRemoteSplit
import EulerLean.Patch.HierarchySourceFullParameterJetC1

/-! Same selected histories: actual coarse rows and coordinate payment.
The nth variance and BOTH own-cutoff current neutral moment tails remain literal.
No coupled-growth closure or endpoint derivative is inferred. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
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
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

private theorem gaussian_mass {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (n:ℕ):
    (∑k:Fin n,Scales.Gamma q L k/(Scales.R L k)^2)≤2*Scales.h L^Scales.beta q:=by
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hr:0<Scales.nu q-2:=sub_pos.mpr (Scales.two_lt_nu hq)
  have hDecay:Real.log 2≤L*(Scales.nu q-2):=by
    rw [Scales.nu_sub_two hq]
    nlinarith only [hScale]
  have hs:=Scales.ExteriorHierarchySums.radius_power_sum_le hL0 hr hDecay 0 n
  have hR0:Scales.R L 0^(Scales.nu q-2)=1:=by simp [Scales.R]
  simp only [Nat.zero_add,hR0,mul_one] at hs
  calc
    _=Scales.h L^Scales.beta q*(∑k∈Finset.range n,Scales.R L k^(Scales.nu q-2)):=by
      rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L k 2)
    _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    _=2*Scales.h L^Scales.beta q:=mul_comm _ _

private theorem lower_rhs_payment
    {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy) (hη:∀j:Fin n,Scales.eta q L j≤1)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (k:Fin n) (i:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T)
    (hClock:∀j:Fin n,t/Scales.tau q L j≤τStar):
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let An:=τn*Scales.h L^Scales.beta q
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    τn*lowerRhs q L κ Λ (1/2) ε μ G k i t≤
      ((542720+2048*Cy)*An+(6144*Cy+3244032*η^2)*(τn/τ))*E:=by
  dsimp only
  classical
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L k
  let dk:=Scales.d q L k
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let b:=fun h j l=>center (μ h j l t)
  let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun (j:Fin n) l=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j l-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j l‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let r:=fun j:Fin n=>max (Scales.R L k) (Scales.R L j)
  let ell:=fun j:Fin n=>if j=k then (1/2:ℝ)*dk/2 else r j/2
  let P:=fun (j:Fin n) l=>‖(b 0 k i-b 0 j l)-(b 1 k i-b 1 j l)‖
  let term:=fun (j:Fin n) (l:Fin 4)=>|Scales.Gamma q L j*ε l| *
    ((16/(ell j)^3)*P j l+(4224*(Scales.a q L j)^2/(ell j)^4)*D j l)
  have hτ:0<τ:=Scales.tau_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hdk:0<dk:=Scales.d_pos q L k
  have hR (j:Fin n):0<Scales.R L j:=Scales.R_pos L j
  have hr (j:Fin n):0<r j:=(hR j).trans_le (le_max_right _ _)
  have hRow:=(hActual t ht hClock).1
  have hCc (j:Fin n):Cc j≤E:=(hRow.2.2.2.2.2.1 j).1
  have hPD (j:Fin n):‖actualParameters q L (μ 1) j (Φ j.castSucc 1) t-
      actualParameters q L (μ 0) j (Φ j.castSucc 0) t‖≤E:=(hRow.2.2.2.2.2.1 j).2
  have hE:0≤E:=(norm_nonneg _).trans (hPD k)
  have hDy (j:Fin n) (l:Fin 4):Dy j l≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left (hPD j) hCy)
  have hD (j:Fin n) (l:Fin 4):D j l≤E:=(hRow.2.2.2.2.1 j l).2
  have hD0 (j:Fin n) (l:Fin 4):0≤D j l:=(hRow.2.2.2.2.1 j l).1
  have hdR (j:Fin n):Scales.d q L j≤Scales.R L j:=by
    have hh:=(div_le_iff₀ (hR j)).mp (Scales.positionRatio_le_one_eighth hq hL j)
    linarith only [hh,hR j]
  have haR (j:Fin n):Scales.a q L j≤r j:=by
    exact (show Scales.a q L j≤Scales.d q L j from by
      simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hη j) (Scales.d_pos q L j).le).trans
      ((hdR j).trans (le_max_right _ _))
  have hSign (j:Fin n) (l:Fin 4):|Scales.Gamma q L j*ε l|=Scales.Gamma q L j:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one]
  have hP (j:Fin n) (l:Fin 4):P j l≤r j*((2+2*Cy)*E):=by
    have hh:=HierarchyAlignedPositions.norm_pair_difference q L b n k j i l
    rw [←sub_sub_sub_comm (b 0 k i) (b 0 j l) (b 1 k i) (b 1 j l)] at hh
    have h1:=mul_le_mul (le_max_left (Scales.R L k) (Scales.R L j)) (hCc k)
      (norm_nonneg _) (hr j).le
    have h2:=mul_le_mul (le_max_right (Scales.R L k) (Scales.R L j)) (hCc j)
      (norm_nonneg _) (hr j).le
    have h3:=mul_le_mul ((hdR k).trans (le_max_left _ _)) (hDy k i) (norm_nonneg _) (hr j).le
    have h4:=mul_le_mul ((hdR j).trans (le_max_right _ _)) (hDy j l) (norm_nonneg _) (hr j).le
    exact hh.trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring))
  have hCross (j:Fin n) (hj:j≠k) (l:Fin 4):
      term j l≤(67840+256*Cy)*(Scales.Gamma q L j/(r j)^2)*E:=by
    have hPr:P j l/r j≤(2+2*Cy)*E:=(div_le_iff₀ (hr j)).mpr (by simpa only [mul_comm] using hP j l)
    have ha:Scales.a q L j/r j≤1:=(div_le_iff₀ (hr j)).mpr (by simpa only [one_mul] using haR j)
    have ha2:(Scales.a q L j/r j)^2≤1:=by
      simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg (Scales.a_pos q L j).le (hr j).le) ha 2
    have hGraph:(Scales.a q L j/r j)^2*D j l≤E:=
      (mul_le_mul ha2 (hD j l) (hD0 j l) zero_le_one).trans_eq (one_mul E)
    have hEq:term j l=(Scales.Gamma q L j/(r j)^2)*
        (128*(P j l/r j)+67584*((Scales.a q L j/r j)^2*D j l)):=by
      dsimp only [term,ell]
      rw [if_neg hj,hSign]
      field_simp [(hr j).ne']
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hPr (by norm_num))
        (mul_le_mul_of_nonneg_left hGraph (by norm_num)))
      (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))).trans_eq (by ring)
  have hSameP (l:Fin 4):P k l≤2*dk*Cy*E:=by
    have he:(b 0 k i-b 0 k l)-(b 1 k i-b 1 k l)=
        dk • ((HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k i)-
          (HierarchyAlignedPositions.normalizedPosition q L b 0 k l-
          HierarchyAlignedPositions.normalizedPosition q L b 1 k l)):=by
      rw [sub_sub_sub_comm,HierarchyAlignedPositions.pair_difference q L b n k k i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [P]
    rw [he,norm_smul,Real.norm_of_nonneg hdk.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hDy k i) (hDy k l))) hdk.le).trans_eq (by ring)
  have hSame (l:Fin 4):term k l≤((2048*Cy+1081344*η^2)/τ)*E:=by
    have hCoeff1:Scales.Gamma q L k*(16/((1/2:ℝ)*dk/2)^3)=1024/(τ*dk):=by
      dsimp only [τ,Scales.tau,dk]
      field_simp [(Scales.d_pos q L k).ne',(Scales.Gamma_pos q L k).ne']
      ring
    have hCoeff2:Scales.Gamma q L k*(4224*(Scales.a q L k)^2/((1/2:ℝ)*dk/2)^4)=1081344*η^2/τ:=by
      dsimp only [τ,Scales.tau,Scales.a,dk]
      field_simp [(Scales.d_pos q L k).ne',(Scales.Gamma_pos q L k).ne']
      ring
    dsimp only [term,ell]
    rw [if_pos rfl,hSign,mul_add,←mul_assoc,←mul_assoc,hCoeff1,hCoeff2]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hSameP l) (by positivity))
      (mul_le_mul_of_nonneg_left (hD k l) (by positivity))).trans_eq (by field_simp [hτ.ne',hdk.ne'];ring)
  let w:=fun j:Fin n=>Scales.Gamma q L j/(r j)^2
  have hMass:(∑j∈Finset.univ.erase k,w j)≤2*Scales.h L^Scales.beta q:=by
    calc
      _≤∑j∈Finset.univ.erase k,Scales.Gamma q L j/(Scales.R L j)^2:=by
        apply Finset.sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_left (Scales.Gamma_pos q L j).le (sq_pos_of_pos (hR j))
          (pow_le_pow_left₀ (hR j).le (le_max_right _ _) 2)
      _≤∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun j _ _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
      _≤2*Scales.h L^Scales.beta q:=gaussian_mass hq hL hScale n
  have hCrossSum:(∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)≤
      (542720+2048*Cy)*Scales.h L^Scales.beta q*E:=by
    calc
      _≤∑j∈Finset.univ.erase k,∑l:Fin 4,(67840+256*Cy)*w j*E:=
        Finset.sum_le_sum fun j hj=>Finset.sum_le_sum fun l _=>hCross j (Finset.mem_erase.mp hj).1 l
      _=(4*(67840+256*Cy))*(∑j∈Finset.univ.erase k,w j)*E:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _≤(4*(67840+256*Cy))*(2*Scales.h L^Scales.beta q)*E:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by positivity)) hE
      _=(542720+2048*Cy)*Scales.h L^Scales.beta q*E:=by ring
  have hSameSum:(∑l∈Finset.univ.erase i,term k l)≤((6144*Cy+3244032*η^2)/τ)*E:=by
    calc
      _≤∑_l∈Finset.univ.erase i,((2048*Cy+1081344*η^2)/τ)*E:=
        Finset.sum_le_sum fun l _=>hSame l
      _=3*(((2048*Cy+1081344*η^2)/τ)*E):=by simp
      _=((6144*Cy+3244032*η^2)/τ)*E:=by ring
  change τn*((∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)+(∑l∈Finset.univ.erase i,term k l))≤_
  exact (mul_le_mul_of_nonneg_left (add_le_add hCrossSum hSameSum) hτn.le).trans_eq (by ring)

/-- OUTPUT only: actual full-gradient payment, with genuine current tails retained. -/
private def FullGradientCoordinateData (q L T κ Λ τStar Cy:ℝ)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀k:Fin n,∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let b:=fun h j l=>center (μ h j l t)
    let bp:=fun h i u=>center (μ h k i u)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*((1/2:ℝ)/4)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
    let ρ:=fun h l=>μ h n l t
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*strength l) (fun l=>μ h j l t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑l:Fin 4,variance (μ h j l t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    let rhs:=fun i:Fin 4=>256*τn*Scales.h L^Scales.beta q*
        HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 i t) (bp 1 i t)+
      16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
      1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Lk:=(542720+2048*Cy)*(τn*Scales.h L^Scales.beta q)+
      (6144*Cy+3244032*η^2)*(τn/τ)
    (∀h:Fin 2,0≤bound h) ∧
    τn*(∑i:Fin 4,A i)≤4*Lk*E+(∑i:Fin 4,rhs i)+4*(bound 0+bound 1)

private theorem full_gradient_payment {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy) (hη:∀j:Fin n,Scales.eta q L j≤1)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hTail:NeutralTailCouplingData q L T κ Λ (1/2) τStar N strength μ n G):
    FullGradientCoordinateData q L T κ Λ τStar Cy N μ n Φ G:=by
  classical
  intro k t ht hClock
  dsimp only
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L k
  let b:=fun h j l=>center (μ h j l t)
  let bp:=fun h i u=>center (μ h k i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*((1/2:ℝ)/4)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let ρ:=fun h l=>μ h n l t
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*strength l) (fun l=>μ h j l t)
  let I:=fun h j=>∫y:Plane,ω h j y • y
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑l:Fin 4,variance (μ h j l t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
    96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let rhs:=fun i:Fin 4=>256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 i t) (bp 1 i t)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Lk:=(542720+2048*Cy)*(τn*Scales.h L^Scales.beta q)+
    (6144*Cy+3244032*η^2)*(τn/τ)
  have hLower (i:Fin 4):τn*lowerRhs q L κ Λ (1/2) strength μ G k i t≤Lk*E:=
    lower_rhs_payment hq hL hScale hCy hη strength (fun l=>by fin_cases l <;> norm_num [strength])
      μ Φ G hActual k i t ht hClock
  have hBound (h:Fin 2):0≤bound h:=((hTail rfl k 0 t ht hClock).1 h).2.1
  have hSingle (i:Fin 4):τn*A i≤Lk*E+rhs i+bound 0+bound 1:=by
    exact (hTail rfl k i t ht hClock).2.trans
      (add_le_add (add_le_add (add_le_add (hLower i) le_rfl) le_rfl) le_rfl)
  refine ⟨hBound,?_⟩
  calc
    _=∑i:Fin 4,τn*A i:=Finset.mul_sum _ _ _
    _≤∑i:Fin 4,(Lk*E+rhs i+bound 0+bound 1):=Finset.sum_le_sum fun i _=>hSingle i
    _=4*Lk*E+(∑i:Fin 4,rhs i)+4*(bound 0+bound 1):=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring



open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1
open scoped ENNReal Topology

private theorem physical_mean_eq (ρ:Fin 4→Plane→ℝ):
    HierarchyNthSourceGradientClock.mean ρ=SourceRigidResidual.mean (fun l=>center (ρ l)):=by
  simp only [HierarchyNthSourceGradientClock.mean,SourceRigidResidual.mean,
    Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

private theorem nth_position_payment {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (k:Fin n) (i:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T)
    (hClock:∀j:Fin n,t/Scales.tau q L j≤τStar):
    HierarchyNthSourceGradientClock.positionDifference L k (fun l=>μ 0 n l t) (fun l=>μ 1 n l t)
      (center (μ 0 k i t)) (center (μ 1 k i t))≤
      (1+Cy)*coordinateMaximum q L κ Λ μ n Φ G t:=by
  let b:=fun h j l=>center (μ h j l t)
  let dy:=HierarchyAlignedPositions.normalizedPosition q L b 0 k i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 k i
  let cc:=HierarchyAlignedPositions.alignedCenterDifference L b n k
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hRow:=(hActual t ht hClock).1
  have hCc:‖cc‖≤E:=(hRow.2.2.2.2.2.1 k).1
  have hDy:‖dy‖≤Cy*E:=(hRow.2.2.1 k i).trans
    (mul_le_mul_of_nonneg_left (hRow.2.2.2.2.2.1 k).2 hCy)
  have hRatio:Scales.d q L k/Scales.R L k≤1:=
    (Scales.positionRatio_le_one_eighth hq hL k).trans (by norm_num)
  have hMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun l=>μ h n l t)=
      HierarchyAlignedPositions.center b h n:=physical_mean_eq _
  have hP:HierarchyNthSourceGradientClock.positionDifference L k (fun l=>μ 0 n l t) (fun l=>μ 1 n l t)
      (b 0 k i) (b 1 k i)=‖Scales.R L k • cc+Scales.d q L k • dy‖/Scales.R L k:=by
    simp only [HierarchyNthSourceGradientClock.positionDifference,hMean]
    rw [sub_sub_sub_comm]
    change ‖(b 0 k i-b 1 k i)-HierarchyAlignedPositions.centerDifference b n‖/Scales.R L k=_
    have he:=HierarchyAlignedPositions.position_difference q L b n k i
    rw [he,add_assoc,add_sub_cancel_left]
  change HierarchyNthSourceGradientClock.positionDifference L k (fun l=>μ 0 n l t) (fun l=>μ 1 n l t)
    (b 0 k i) (b 1 k i)≤_
  rw [hP]
  calc
    _≤(‖Scales.R L k • cc‖+‖Scales.d q L k • dy‖)/Scales.R L k:=
      div_le_div_of_nonneg_right (norm_add_le _ _) (Scales.R_pos L k).le
    _=‖cc‖+(Scales.d q L k/Scales.R L k)*‖dy‖:=by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (Scales.R_pos L k).le,
        Real.norm_of_nonneg (Scales.d_pos q L k).le,add_div,mul_div_cancel_left₀ _ (Scales.R_pos L k).ne',
        ←div_mul_eq_mul_div]
    _≤E+Cy*E:=add_le_add hCc
      ((mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)).trans (by simpa only [one_mul] using hDy))
    _=(1+Cy)*E:=by ring



open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1
open scoped ENNReal Topology

/-- OUTPUT only: aligned nth positions are paid; true Q/V and both current tails remain. -/
private def ReducedFullGradientCoordinateData (q L T κ Λ τStar Cy:ℝ)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀k:Fin n,∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let b:=fun h j l=>center (μ h j l t)
    let bp:=fun h i u=>center (μ h k i u)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*((1/2:ℝ)/4)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
    let ρ:=fun h l=>μ h n l t
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*strength l) (fun l=>μ h j l t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑l:Fin 4,variance (μ h j l t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Lk:=(542720+2048*Cy)*(τn*Scales.h L^Scales.beta q)+
      (6144*Cy+3244032*η^2)*(τn/τ)
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    let An:=τn*Scales.h L^Scales.beta q
    let Lfull:=4*Lk+1024*(1+Cy)*An
    (∀h:Fin 2,0≤bound h) ∧
    τn*(∑i:Fin 4,A i)≤Lfull*E+64*Scales.positionRatio q L n^3*Q+
      5632*Scales.eta q L n^2*V+4*(bound 0+bound 1)

private theorem reduced_full_gradient_payment {q L T κ Λ τStar Cy Cphase Ccompare:ℝ} {n:ℕ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy) (hη:∀j:Fin n,Scales.eta q L j≤1)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hTail:NeutralTailCouplingData q L T κ Λ (1/2) τStar N strength μ n G):
    ReducedFullGradientCoordinateData q L T κ Λ τStar Cy N μ n Φ G:=by
  classical
  intro k t ht hClock
  dsimp only
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L k
  let b:=fun h j l=>center (μ h j l t)
  let bp:=fun h i u=>center (μ h k i u)
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*((1/2:ℝ)/4)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
  let ρ:=fun h l=>μ h n l t
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*strength l) (fun l=>μ h j l t)
  let I:=fun h j=>∫y:Plane,ω h j y • y
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑l:Fin 4,variance (μ h j l t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
    96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let rhs:=fun i:Fin 4=>256*τn*Scales.h L^Scales.beta q*
      HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (bp 0 i t) (bp 1 i t)+
    16*Scales.positionRatio q L n^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
    1408*Scales.eta q L n^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Lk:=(542720+2048*Cy)*(τn*Scales.h L^Scales.beta q)+
    (6144*Cy+3244032*η^2)*(τn/τ)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)
  let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
  let An:=τn*Scales.h L^Scales.beta q
  let Lfull:=4*Lk+1024*(1+Cy)*An
  have hRaw:=full_gradient_payment hq hL hScale hCy hη N μ Φ G hActual hTail k t ht hClock
  have hAn:0≤An:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hNth (i:Fin 4):rhs i≤256*An*((1+Cy)*E)+16*Scales.positionRatio q L n^3*Q+
      1408*Scales.eta q L n^2*V:=by
    have hP:=nth_position_payment hq hL hCy μ Φ G hActual k i t ht hClock
    have hWeight:0≤256*τn*Scales.h L^Scales.beta q:=by
      simpa only [An,mul_assoc] using mul_nonneg (by norm_num : (0:ℝ)≤256) hAn
    have hScaled:=mul_le_mul_of_nonneg_left hP hWeight
    have hAssoc:256*τn*Scales.h L^Scales.beta q*((1+Cy)*E)=256*An*((1+Cy)*E):=by
      dsimp only [An]
      ring
    exact add_le_add (add_le_add (hScaled.trans_eq hAssoc) le_rfl) le_rfl
  have hSum:(∑i:Fin 4,rhs i)≤1024*An*((1+Cy)*E)+64*Scales.positionRatio q L n^3*Q+
      5632*Scales.eta q L n^2*V:=by
    calc
      _≤∑_i:Fin 4,(256*An*((1+Cy)*E)+16*Scales.positionRatio q L n^3*Q+
        1408*Scales.eta q L n^2*V):=Finset.sum_le_sum fun i _=>hNth i
      _=1024*An*((1+Cy)*E)+64*Scales.positionRatio q L n^3*Q+
        5632*Scales.eta q L n^2*V:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  refine ⟨hRaw.1,?_⟩
  exact (hRaw.2.trans (add_le_add (add_le_add le_rfl hSum) le_rfl)).trans_eq
    (by dsimp only [Lfull];ring)



open Set MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal

/-- A new universal configuration constant precedes every actual query.
All hard premises are PRIVATE applications of already-produced parent outputs. -/
private theorem exists_fine_configuration_payment : ∃ Cfine:ℝ,1≤Cfine ∧
    ∀(q L:ℝ)(n:ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(t:ℝ),
    let d:=Scales.d q L n
    let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    (∀h,(∀i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
        Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
        center (density d 1 (μ h n i t))=d⁻¹ • center (μ h n i t)) ∧
      (p h).1∈smallSaddleBox ∧ ‖(p h).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density d 1 (μ h n i t)))=
        inverseTuple (p h))→
    let b:=fun h k i=>center (μ h k i t)
    let c:=fun h=>HierarchyAlignedPositions.center b h n
    let y:=fun h i=>center (density d 1 (μ h n i t))
    let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
    let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i) ∧
    (∀h,m h=d⁻¹ • c h) ∧
    (∀h,Y h=inverseConfiguration (p h)) ∧
    Q=(∑i:Fin 4,‖Y 0 i-Y 1 i‖) ∧
    Q=(∑i:Fin 4,‖inverseConfiguration (p 1) i-inverseConfiguration (p 0) i‖) ∧
    (∀i:Fin 4,‖Y 0 i-Y 1 i‖≤Cfine*‖p 1-p 0‖) ∧
    Q≤4*Cfine*‖p 1-p 0‖ :=by
  obtain ⟨Cfine,hCfine,hStatic⟩:=SourceConfigurationDifference.exists_bound
  refine ⟨Cfine,hCfine,?_⟩
  intro q L n μ Φ t
  dsimp only
  let d:=Scales.d q L n
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  intro hParam
  let b:=fun h k i=>center (μ h k i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  -- BOTH actual first rows precede unsigned-mean scaling and reconstruction.
  have hMom (h:Fin 2) (i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i:=(hParam h).1 i
  have hMean (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):Y h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [(hParam h).2.2.2] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    change d⁻¹ • (b h n i-c h)=inverseConfiguration (p h) i
    rw [smul_sub,←(hMom h i).2.2,←hMean h,←congrFun hRec i,add_sub_cancel_left]
  have hPhysicalMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun i=>μ h n i t)=c h:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  have hQ:Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=by
    simp only [Q,HierarchyNthSourceGradientClock.shapeDifference,hPhysicalMean]
    change (∑i:Fin 4,‖(b 0 n i-c 0)-(b 1 n i-c 1)‖)/d=∑i:Fin 4,‖Y 0 i-Y 1 i‖
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  have hQInv:Q=∑i:Fin 4,‖inverseConfiguration (p 1) i-inverseConfiguration (p 0) i‖:=by
    rw [hQ,hY 0,hY 1]
    exact Finset.sum_congr rfl (fun i _=>norm_sub_rev _ _)
  have hConfig:‖inverseConfiguration (p 1)-inverseConfiguration (p 0)‖≤Cfine*‖p 1-p 0‖:=
    hStatic (p 1) (p 0) (hParam 1).2.1 (hParam 0).2.1
      (hParam 1).2.2.1 (hParam 0).2.2.1
  have hEach (i:Fin 4):‖Y 0 i-Y 1 i‖≤Cfine*‖p 1-p 0‖:=by
    rw [hY 0,hY 1,norm_sub_rev]
    exact (norm_le_pi_norm (inverseConfiguration (p 1)-inverseConfiguration (p 0)) i).trans hConfig
  refine ⟨hMom,hMean,hY,hQ,hQInv,hEach,?_⟩
  calc
    Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=hQ
    _≤∑i:Fin 4,Cfine*‖p 1-p 0‖:=Finset.sum_le_sum (fun i _=>hEach i)
    _=4*Cfine*‖p 1-p 0‖:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]




open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1
open scoped ENNReal Topology

/-- OUTPUT only: the genuine nth configuration is now paid by its actual full
parameter difference. Its variance and BOTH own-cutoff current tails remain. -/
def PaidFullGradientCoordinateData (q L T κ Λ τStar Cy Cfine:ℝ)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀k:Fin n,∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let b:=fun h j l=>center (μ h j l t)
    let bp:=fun h i u=>center (μ h k i u)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*((1/2:ℝ)/4)) (Vp 0 i) (Vp 1 i) (bp 0 i) (bp 1 i) t
    let ρ:=fun h l=>μ h n l t
    let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
    let ω:=fun h j=>ClusterEnergy.vorticity (fun l=>Scales.Gamma q L j*strength l) (fun l=>μ h j l t)
    let I:=fun h j=>∫y:Plane,ω h j y • y
    let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
      ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
      ∑l:Fin 4,variance (μ h j l t)
    let J:=fun h=>Finset.Ico (n+1) (N h+1)
    let bound:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈J h,‖I h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Lk:=(542720+2048*Cy)*(τn*Scales.h L^Scales.beta q)+
      (6144*Cy+3244032*η^2)*(τn/τ)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    let An:=τn*Scales.h L^Scales.beta q
    let Lfull:=4*Lk+1024*(1+Cy)*An
    (∀h:Fin 2,0≤bound h) ∧
    τn*(∑i:Fin 4,A i)≤Lfull*E+256*Cfine*Scales.positionRatio q L n^3*
      ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖+
      5632*Scales.eta q L n^2*V+4*(bound 0+bound 1)

private def PaidFullGradientCapability (Cfine:ℝ):Prop:=
    ∀(q L T κ Λ τStar Cy Cphase Ccompare:ℝ)(n:ℕ)
      (N:Fin 2→ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
      (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ),
    3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→0≤Cy→
    (∀j:Fin n,Scales.eta q L j≤1)→
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G→
    NeutralTailCouplingData q L T κ Λ (1/2) τStar N strength μ n G→
    (∀t∈Icc (0:ℝ) T,∀h:Fin 2,
      (∀i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i t) x • x) volume ∧
        center (density (Scales.d q L n) 1 (μ h n i t))=(Scales.d q L n)⁻¹ • center (μ h n i t)) ∧
      (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
        inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))→
    PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine N μ n Φ G

private theorem exists_paid_full_gradient : ∃ Cfine:ℝ,1≤Cfine ∧ PaidFullGradientCapability Cfine :=by
  obtain ⟨Cfine,hCfine,hFine⟩:=exists_fine_configuration_payment
  refine ⟨Cfine,hCfine,?_⟩
  intro q L T κ Λ τStar Cy Cphase Ccompare n N μ Φ G hq hL hScale hCy hη hActual hTail hParam
  have hReduced:=reduced_full_gradient_payment hq hL hScale hCy hη N μ Φ G hActual hTail
  intro k t ht hClock
  have hBase:=hReduced k t ht hClock
  have hFineAt:=hFine q L n μ Φ t (hParam t ht)
  have hQ:HierarchyNthSourceGradientClock.shapeDifference q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)≤
      4*Cfine*‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
        actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖:=hFineAt.2.2.2.2.2.2
  have hw:0≤64*Scales.positionRatio q L n^3:=mul_nonneg (by norm_num)
    (pow_nonneg (div_nonneg (Scales.d_pos q L n).le (Scales.R_pos L n).le) _)
  have hWeighted:=mul_le_mul_of_nonneg_left hQ hw
  dsimp only at hBase ⊢
  refine ⟨hBase.1,?_⟩
  exact (hBase.2.trans
    (add_le_add (add_le_add (add_le_add le_rfl hWeighted) le_rfl) le_rfl)).trans_eq (by ring)



open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerPhasePatchC1
open scoped ENNReal Topology

private theorem coarse_l384_payment
    {q L T κ Λ τStar Cy Cphase Ccompare R M C:ℝ} {n:ℕ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let a:=Scales.a q L j
    let ell:=d/4
    let b:=fun h k i=>center (μ h k i t)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
      (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
    let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
      (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
    let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
    let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
    let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    (τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i) ∧
    (τn/d)*(∑i:Fin 4,L384 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖≤
      (4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=d/4
  let b:=fun h k i=>center (μ h k i t)
  let Y:=fun h i=>HierarchyAlignedPositions.normalizedPosition q L b h j i
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
    (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
  let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
  let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
  let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
    ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<τn:=Scales.tau_pos q L n
  have hRow:=(hActual t ht hClock).1
  have hP:‖p 1-p 0‖≤E:=(hRow.2.2.2.2.2.1 j).2
  have hD (l:Fin 4):D l≤E:=(hRow.2.2.2.2.1 j l).2
  have hDy (l:Fin 4):‖Y 0 l-Y 1 l‖≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left hP hCy)
  have hPos (i l:Fin 4):position i l≤2*d*Cy*E:=by
    have he:(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)=
        d • ((Y 0 i-Y 1 i)-(Y 0 l-Y 1 l)):=by
      rw [sub_sub_sub_comm,HierarchyAlignedPositions.pair_difference q L b n j j i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [position]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hDy i) (hDy l))) hd.le).trans_eq (by ring)
  have hCoeff1:Scales.Gamma q L j*(4224*a^2/ell^3)=270336*(d/τ)*η^2:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  have hCoeff2:Scales.Gamma q L j*(384*a^2/ell^4)=98304*η^2/τ:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  let pairCap:=(270336+196608*Cy)*(d/τ)*η^2*E
  have hPair (i l:Fin 4):|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)≤pairCap:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,mul_add,
      ←mul_assoc,←mul_assoc,hCoeff1,hCoeff2]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hD l) (by positivity))
      (mul_le_mul_of_nonneg_left (hPos i l) (by positivity))).trans_eq (by dsimp only [pairCap];ring)
  have hPairSum (i:Fin 4):
      (∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
        ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l))≤3*pairCap:=by
    calc
      _≤∑_l∈Finset.univ.erase i,pairCap:=Finset.sum_le_sum fun l _=>hPair i l
      _=3*pairCap:=by simp
  have hBase (i:Fin 4):B i≤C*η^2*((d/τ)*M*E+d*η^2*A i):=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hD i) (by positivity)) le_rfl) (by positivity)
  have hSum:(∑i:Fin 4,L384 i)≤
      4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
    calc
      _≤∑i:Fin 4,(C*η^2*((d/τ)*M*E+d*η^2*A i)+3*pairCap):=
        Finset.sum_le_sum fun i _=>add_le_add (hBase i) (hPairSum i)
      _=4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,←Finset.mul_sum]
        ring
  have hMain:(τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
    apply (mul_le_mul_of_nonneg_left hSum (div_pos hτn hd).le).trans_eq
    dsimp only [pairCap]
    field_simp [hd.ne',hτ.ne']
    ring
  refine ⟨hMain,?_⟩
  have hAbs:0≤Cabs:=by
    dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant]
    positivity
  exact (add_le_add hMain (mul_le_mul_of_nonneg_left hP (by positivity))).trans_eq (by ring)

/-- OUTPUT only: actual phase patches at the exact observer clock tau_n.
The certified point packet already uses the honest coarse geometry sigmaObs=1/2;
later residual queries may specialize their normalized radius to 2*eta_j.
No normalized-radius premise or new geometry is introduced here. -/
def CoarsePhasePatchData (q L T κ Λ R M C τStar Cy Cpatch:ℝ)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀j:Fin n,∀t∈Icc (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let a:=Scales.a q L j
    let ell:=d/4
    let b:=fun h i u=>center (μ h j i u)
    let Γ:=fun l=>Scales.Gamma q L j*ε l
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let remote:=fun h u=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun k l=>μ h k l u)
    let point:=fun h i u=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i u-b h l u)
    let obs:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-Vp h i u (b h i u)
    let Q:=fun h i l u=>canonicalVelocity (fun y=>Γ l*μ h j l u y) (b h i u)-
      (Γ l) • kernel (b h i u-b h l u)
    let r:=fun h i u=>(∫x:Plane,μ h j i u x • Vp h i u x)-
      (remote h u (b h i u)+point h i u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i) t
    let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
      (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
    let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
    let position:=fun i l=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
    let L96:=fun i=>B i+∑l∈Finset.univ.erase i,|Γ l| *
      ((4224*a^2/ell^3)*D l+(96/ell^4)*variance (μ 1 j l t)*position i l)
    let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Γ l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    let eObs:=fun h:Fin 2=>fun i:Fin 4=>(τn/d) • r h i t
    let P:=fun h=>SourcePhaseProjection.angular (inverseTuple (p h)) (CenteredChart.axesCLM (eObs h))
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h j i t) x • x) volume ∧
      center (density d 1 (μ h j i t))=d⁻¹ • b h i t) ∧
    (∀i h,Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume ∧
      r h i t=obs h i t+∑l∈Finset.univ.erase i,Q h i l t) ∧
    (∀h,P h=HierarchySourcePhaseResidualC1.patch (p h) (eObs h)) ∧
    |P 1-P 0|≤Cpatch*((τn/d)*(∑i:Fin 4,L96 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖) ∧
    |P 1-P 0|≤Cpatch*((τn/d)*(∑i:Fin 4,L384 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖) ∧
    |P 1-P 0|≤Cpatch*((4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+
      C*τn*η^4*(∑i:Fin 4,A i))

private theorem coarse_phase_patch_payment {q L T κ Λ R M C τStar Cy Cphase Ccompare Cpatch:ℝ}
    {n:ℕ} (hCy:0≤Cy) (hM:0≤M) (hC:0≤C) (hPatchC:0≤Cpatch)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPoint:∀j:Fin n,PointRemainderData q L T κ Λ R M C (1/2) τStar N ε μ j (G j))
    (hPatch:∀j:Fin n,PhasePatchData q L T κ Λ R M C (1/2) τStar Cpatch N ε μ j (G j))
    (hBox:∀t∈Icc (0:ℝ) T,∀h (j:Fin n),
      (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16)
    (hChart:∀t∈Icc (0:ℝ) T,∀h (j:Fin n),CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t)):
    CoarsePhasePatchData q L T κ Λ R M C τStar Cy Cpatch N ε μ n Φ G:=by
  intro j t ht hClock
  dsimp only
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  -- BOTH moment rows and the actual full point remainder precede projection.
  have hMom:=(hPatch j t ht (hClock j)).1
  have hRem (i:Fin 4):=(hPoint j t ht (hClock j) i).1
  have hProjection:=(hPatch j t ht (hClock j)).2 p
    (fun h=>(hBox t ht h j).1) (fun h=>(hBox t ht h j).2)
    (fun h=>hChart t ht h j) (Scales.tau q L n) (Scales.tau_pos q L n)
  have hScalar:=(coarse_l384_payment (R:=R) hCy hM hC N ε hε μ Φ G hActual j t ht hClock).2
  have hEll:(1/2:ℝ)*Scales.d q L j/2=Scales.d q L j/4:=by ring
  simp only [hEll] at hProjection
  exact ⟨hMom,hRem,fun _=>rfl,hProjection.1,hProjection.2,
    hProjection.2.trans (mul_le_mul_of_nonneg_left hScalar hPatchC)⟩




open Set Vortex FullChartSmooth SourceQuadraticOffsetDifference

def CoarseInternalQuadraticCapability (Ccentral CqShape CqPhase:ℝ):Prop:=
    ∀(p₁ p₀:Parameters)(ρ:ℝ),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→
    ‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→0≤ρ→
    let Δ:=‖p₁-p₀‖
    let Q:=(‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖+
      ‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖
    let A:=SourceCoarseShapeRate.central p₁.1-SourceCoarseShapeRate.central p₀.1
    let E:=SourceQuadraticShapeDifference.coordinateError p₁-
      SourceQuadraticShapeDifference.coordinateError p₀
    let e:=SourceQuadraticPhaseDifference.phaseError p₁-SourceQuadraticPhaseDifference.phaseError p₀
    ‖p₁.2.2-p₀.2.2‖≤Δ ∧ ‖shapeCoordinates p₁-shapeCoordinates p₀‖≤Δ ∧
    0≤Q ∧ Q≤(33/256)*Δ ∧
    ‖A‖≤Ccentral*Δ ∧ ‖E‖≤CqShape*Q ∧ |e|≤CqPhase*Q ∧
    ρ*‖A+E‖≤ρ*(Ccentral*Δ+CqShape*Q) ∧
    ρ*‖A+E‖≤ρ*(Ccentral+(33/256)*CqShape)*Δ ∧
    ρ*|e|≤ρ*CqPhase*Q ∧
    ρ*|e|≤ρ*(33/256)*CqPhase*Δ

private theorem exists_coarse_internal_quadratic_payment :
    ∃ Ccentral CqShape CqPhase:ℝ,1≤Ccentral ∧ 0<CqShape ∧ 0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase :=by
  obtain ⟨Ccentral,hCcentral,hCentral⟩:=SourceCoarseShapeRate.exists_bound
  obtain ⟨CqShape,hCqShape,hShape⟩:=SourceQuadraticShapeDifference.exists_bound
  obtain ⟨CqPhase,hCqPhase,hPhase⟩:=SourceQuadraticPhaseDifference.exists_bound
  refine ⟨Ccentral,CqShape,CqPhase,hCcentral,hCqShape,hCqPhase,?_⟩
  intro p₁ p₀ ρ hp₁ hp₀ hξ₁ hξ₀ hρ
  dsimp only
  let Δ:=‖p₁-p₀‖
  let Q:=(‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖+
    ‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖
  let A:=SourceCoarseShapeRate.central p₁.1-SourceCoarseShapeRate.central p₀.1
  let E:=SourceQuadraticShapeDifference.coordinateError p₁-
    SourceQuadraticShapeDifference.coordinateError p₀
  let e:=SourceQuadraticPhaseDifference.phaseError p₁-SourceQuadraticPhaseDifference.phaseError p₀
  have hCcentral0:0≤Ccentral:=(by norm_num:(0:ℝ)≤1).trans hCcentral
  have hOffset:‖p₁.2.2-p₀.2.2‖≤Δ:=
    (norm_snd_le (p₁-p₀).2).trans (norm_snd_le (p₁-p₀))
  have hCoordinates:‖shapeCoordinates p₁-shapeCoordinates p₀‖≤Δ:=by
    apply norm_prod_le_iff.mpr
    exact ⟨norm_fst_le (p₁-p₀),(norm_fst_le (p₁-p₀).2).trans (norm_snd_le (p₁-p₀))⟩
  have hQ0:0≤Q:=add_nonneg
    (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hSum:‖p₁.2.2‖+‖p₀.2.2‖≤1/8:=
    (add_le_add hξ₁ hξ₀).trans_eq (by norm_num)
  have hSquare:‖p₀.2.2‖^2≤1/256:=by
    calc
      _=‖p₀.2.2‖*‖p₀.2.2‖:=pow_two _
      _≤(1/16)*(1/16):=mul_le_mul hξ₀ hξ₀ (norm_nonneg _) (by norm_num)
      _=1/256:=by norm_num
  have hQ:Q≤(33/256)*Δ:=by
    have hFirst:=mul_le_mul hSum hOffset (norm_nonneg _) (by norm_num:(0:ℝ)≤1/8)
    have hSecond:=mul_le_mul hSquare hCoordinates (norm_nonneg _) (by norm_num:(0:ℝ)≤1/256)
    exact (add_le_add hFirst hSecond).trans_eq (by ring)
  have hA:‖A‖≤Ccentral*Δ:=
    (hCentral p₁.1 hp₁ p₀.1 hp₀).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p₁-p₀)) hCcentral0)
  have hE:‖E‖≤CqShape*Q:=hShape p₁ p₀ hp₁ hp₀ hξ₁ hξ₀
  have he:|e|≤CqPhase*Q:=hPhase p₁ p₀ hp₁ hp₀ hξ₁ hξ₀
  have hAE:‖A+E‖≤Ccentral*Δ+CqShape*Q:=
    (norm_add_le A E).trans (add_le_add hA hE)
  have hAEcoarse:‖A+E‖≤(Ccentral+(33/256)*CqShape)*Δ:=by
    exact (hAE.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQ hCqShape.le))).trans_eq (by ring)
  have heCoarse:|e|≤(33/256)*CqPhase*Δ:=
    (he.trans (mul_le_mul_of_nonneg_left hQ hCqPhase.le)).trans_eq (by ring)
  refine ⟨hOffset,hCoordinates,hQ0,hQ,hA,hE,he,
    mul_le_mul_of_nonneg_left hAE hρ,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hAEcoarse hρ).trans_eq (mul_assoc _ _ _).symm
  · exact (mul_le_mul_of_nonneg_left he hρ).trans_eq (mul_assoc _ _ _).symm
  · exact (mul_le_mul_of_nonneg_left heCoarse hρ).trans_eq (by ring)



open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal Topology

private theorem observed_shape_at
    {H q L δ t tinObs sObs:ℝ} (hH:0<H) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {j n N:ℕ} (hjn:j≤n) (hnN:n≤N)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 k i x)
    (hmass:∀k≤N,∀i,(∫x:Plane,μ0 k i x)=1)
    (hc:∀k≤N,∀i,HasCompactSupport (μ0 k i))
    (hμ:∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (ht:t∈Ioo (0:ℝ) H) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (Φ:ℝ→ℝ) (Z:Plane)
    (hcarrier:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0)
    (hCenters:∀i,centers (μ j) i t∈
      Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j))
    (r ell:ℝ) (hr:0<r) (hell:0<ell) (hrl:r≤ell/8) (hMargin:4*(Scales.d q L j*r)<δ*Scales.R L j)
    (hsupp:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (center (density (Scales.d q L j) 1 (μ j i t))) r→
        density (Scales.d q L j) 1 (μ j i t) x=0)
    (hsep:∀i k,k≠i→ell≤‖center (density (Scales.d q L j) 1 (μ j i t))-
      center (density (Scales.d q L j) 1 (μ j k t))‖)
    (hp:(actualParameters q L μ j Φ t).1∈smallSaddleBox)
    (hξ:‖(actualParameters q L μ j Φ t).2.2‖≤1/16)
    (hchart:CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ j i t)))=
      inverseTuple (actualParameters q L μ j Φ t)):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let u:=t/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let y:=fun z i=>centers ν i z
    let p:=actualParameters q L μ j Φ t
    let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
    let Hl:=centered 0 τ d (commonLower q L n j strength μ) u m
    let Hspecial:=if j<n then centered 0 τ d
      (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0
    let Hu:=centered 0 τ d (upper q L N n strength μ) u m
    let e:=fun i=>deriv (centroid (ν i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
    let central:SourceShapeProjection.Shape:=(0,coordinateRate p.1*p.1.2.1,-coordinateRate p.1*p.1.2.2)
    let rhs:=central+SourceQuadraticShapeDifference.coordinateError p+
      SourceShapeProjection.projected p Hl+SourceShapeProjection.projected p Hspecial+
      SourceShapeProjection.projected p Hu+HierarchySourceShapeResidualC1.patch p e
    let rho:=Scales.tau q L n/τ
    HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N Ω μ ∧
    (∀i,Integrable (fun x:Plane=>ν i u x*‖x-centers ν i u‖^2) volume) ∧
    (∀i,Integrable (fun x:Plane=>ν i u x • un u x) volume) ∧
    HasDerivAt y (fun i=>centroidRate (ν i) un u) u ∧
    HasDerivAt (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).1)
      (rho • rhs) sObs ∧
    deriv (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).1) sObs=rho • rhs:=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centers ν i z
  let p:=actualParameters q L μ j Φ t
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let Hl:=centered 0 τ d (commonLower q L n j strength μ) u m
  let Hspecial:=if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0
  let Hu:=centered 0 τ d (upper q L N n strength μ) u m
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let central:SourceShapeProjection.Shape:=(0,coordinateRate p.1*p.1.2.1,-coordinateRate p.1*p.1.2.2)
  let rhs:=central+SourceQuadraticShapeDifference.coordinateError p+
    SourceShapeProjection.projected p Hl+SourceShapeProjection.projected p Hspecial+
    SourceShapeProjection.projected p Hu+HierarchySourceShapeResidualC1.patch p e
  have hτ:0<τ:=Scales.tau_pos q L j
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime':time 0 (Scales.tau q L j) u=t:=hTime
  have hu:u∈Ioo (0:ℝ) (H/τ):=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hRaw:HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N Ω μ:=by
    exact HierarchySourceOffsetEquationC1.equation_at hH (hjn.trans hnN)
      hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop (hc j (hjn.trans hnN))
      (hμ j (hjn.trans hnN)) (by simpa only [hTime'] using ht)
  obtain ⟨C,hC,hActual⟩:=HierarchySourceShapeResidualC1.exists_bound
  have hEnd:0+τ*(H/τ)≤H:=by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hData:=hActual hH hq hL hScale hδ hδmax (hjn.trans hnN)
    (div_nonneg hH.le hτ.le) (le_refl (0:ℝ)) hEnd hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit
    h1 hTop hpos hmass hc hμ u hu Z
    (by simpa only [hTime'] using hcarrier)
    (by simpa only [hTime'] using hCenters) r ell hr hell hrl hMargin
    (by simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime'] using hsupp)
    (by simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime'] using hsep)
    p hp hξ (by simpa only [p,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime'] using hchart)
  have hWhole (x:Plane):Vn u x=velocity 0 τ d
      (fun t x=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k i=>μ k i t) x) u x:=
    hRaw.1.1 x
  have hFrozen:(fun x=>Vn u (m+x)-Vn u m)=
      centered 0 τ d
        (fun t x=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k i=>μ k i t) x) u m:=by
    funext x
    rw [hWhole,hWhole]
    simp only [velocity,centered,smul_add,smul_sub]
  have hFields:(fun x=>Vn u (m+x)-Vn u m)=Hl+Hspecial+Hu:=by
    rw [hFrozen]
    funext x
    have hh:=HierarchyCommonObserverRemoteSplit.centered_split q L 0 τ d hjn hnN strength μ u m x
    by_cases hlt:j<n
    · simpa only [Hl,Hspecial,Hu,if_pos hlt,Pi.add_apply] using hh
    · simpa only [Hl,Hspecial,Hu,if_neg hlt,Pi.add_apply,Pi.zero_apply] using hh
  have hProject:SourceShapeProjection.projected p (fun x=>Vn u (m+x))=
      SourceShapeProjection.projected p Hl+SourceShapeProjection.projected p Hspecial+
      SourceShapeProjection.projected p Hu:=by
    rw [←SourceShapeProjection.projected_center p (fun x=>Vn u (m+x))]
    simp only [add_zero]
    rw [hFields,SourceShapeProjection.projected_add,SourceShapeProjection.projected_add]
  let Q:=fun z=>SourceShapeProjection.shapeMap (CenteredChart.axesCLM (y z))
  have hNative:HasDerivAt Q rhs u:=by
    apply hData.2.2.2.1.congr_deriv
    rw [hProject]
    change central+SourceQuadraticShapeDifference.coordinateError p+
      (SourceShapeProjection.projected p Hl+SourceShapeProjection.projected p Hspecial+
        SourceShapeProjection.projected p Hu)+HierarchySourceShapeResidualC1.patch p e=rhs
    simp only [rhs,add_assoc]
  let clock:=fun z=>time tinObs (Scales.tau q L n) z/τ
  have hClockAt:clock sObs=u:=by dsimp only [clock,u];rw [hObs]
  have hClock:HasDerivAt clock (Scales.tau q L n/τ) sObs:=by
    convert! (((hasDerivAt_id sObs).const_mul (Scales.tau q L n)).const_add tinObs).div_const τ using 1
    simp only [mul_one]
  have hPath:(fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).1)=
      fun z=>Q (clock z):=by
    funext z
    simp only [actualParameters,Q,y,ClusterCorrectedTransport.centers,ν,
      SourceNormalizationExteriorC1.components,SourceShapeProjection.shapeMap,clock,time,
      zero_add,mul_div_cancel₀ _ hτ.ne']
    rfl
  have hAt:HasDerivAt Q rhs (clock sObs):=by rw [hClockAt];exact hNative
  have hObserved:HasDerivAt
      (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).1)
      ((Scales.tau q L n/τ) • rhs) sObs:=by
    rw [hPath]
    exact hAt.scomp sObs hClock
  exact ⟨hRaw,hData.1,hData.2.1,hData.2.2.1,hObserved,hObserved.deriv⟩



set_option autoImplicit false
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField SourceOffsetProjection
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal Topology

private theorem observed_offset_at
    {H q L t tinObs sObs:ℝ} (hH:0<H) {j n N:ℕ} (hjn:j≤n) (hnN:n≤N)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ0 j i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (ht:t∈Ioo (0:ℝ) H) (hObs:time tinObs (Scales.tau q L n) sObs=t) (Φ:ℝ→ℝ):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let u:=t/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let y:=fun z i=>centroid (ν i) z
    let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
    let yc:=fun i=>y u i-m
    let Xi:=fun z=>Loff (y z)
    let Hl:=centered 0 τ d (commonLower q L n j strength μ) u m
    let Hspecial:=if j<n then centered 0 τ d
      (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0
    let Hu:=centered 0 τ d (upper q L N n strength μ) u m
    let e:=fun i=>deriv (centroid (ν i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
    let rhs:=projected yc Hl+projected yc Hspecial+projected yc Hu+Loff e
    let rho:=Scales.tau q L n/τ
    HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N Ω μ ∧
    HasDerivAt Xi rhs u ∧ deriv Xi u=rhs ∧
    HasDerivAt (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).2.2)
      (rho • rhs) sObs ∧
    deriv (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).2.2) sObs=rho • rhs:=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centroid (ν i) z
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let yc:=fun i=>y u i-m
  let Xi:=fun z=>Loff (y z)
  let Hl:=centered 0 τ d (commonLower q L n j strength μ) u m
  let Hspecial:=if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0
  let Hu:=centered 0 τ d (upper q L N n strength μ) u m
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let rhs:=projected yc Hl+projected yc Hspecial+projected yc Hu+Loff e
  have hτ:0<τ:=Scales.tau_pos q L j
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime':time 0 (Scales.tau q L j) u=t:=hTime
  have hRaw:HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N Ω μ:=
    HierarchySourceOffsetEquationC1.equation_at hH (hjn.trans hnN)
      hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ (by simpa only [hTime'] using ht)
  have hJet:HasDerivAt y ((field (y u)+(fun i=>Vn u (y u i)))+e) u:=hRaw.2.1
  have hLRaw:Loff ((field (y u)+(fun i=>Vn u (y u i)))+e)=
      Loff (fun i=>Vn u (y u i))+Loff e:=by
    rw [map_add,map_add,Loff_internal_field,zero_add]
  have hCentered:Loff (fun i=>Vn u (y u i))=
      Loff (fun i=>Vn u (y u i)-Vn u m):=by
    change Loff (fun i=>Vn u (y u i))=
      Loff ((fun i=>Vn u (y u i))-(fun _=>Vn u m))
    rw [map_sub,Loff_constant,sub_zero]
  have hWhole (x:Plane):Vn u x=velocity 0 τ d
      (fun t x=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k i=>μ k i t) x) u x:=
    hRaw.1.1 x
  have hFrozen:(fun x=>Vn u (m+x)-Vn u m)=
      centered 0 τ d
        (fun t x=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k i=>μ k i t) x) u m:=by
    funext x
    rw [hWhole,hWhole]
    simp only [velocity,centered,smul_add,smul_sub]
  have hFields:(fun x=>Vn u (m+x)-Vn u m)=Hl+Hspecial+Hu:=by
    rw [hFrozen]
    funext x
    have hh:=HierarchyCommonObserverRemoteSplit.centered_split q L 0 τ d hjn hnN strength μ u m x
    by_cases hlt:j<n
    · simpa only [Hl,Hspecial,Hu,if_pos hlt,Pi.add_apply] using hh
    · simpa only [Hl,Hspecial,Hu,if_neg hlt,Pi.add_apply,Pi.zero_apply] using hh
  have hRows:(fun i=>Vn u (y u i)-Vn u m)=
      (fun i=>Hl (yc i))+(fun i=>Hspecial (yc i))+(fun i=>Hu (yc i)):=by
    funext i
    have hh:=congrFun hFields (y u i-m)
    simpa only [yc,add_sub_cancel,Pi.add_apply] using hh
  have hProj:Loff (fun i=>Vn u (y u i))=
      projected yc Hl+projected yc Hspecial+projected yc Hu:=by
    rw [hCentered,hRows,map_add,map_add]
    rfl
  have hL:Loff ((field (y u)+(fun i=>Vn u (y u i)))+e)=rhs:=by
    rw [hLRaw,hProj]
  have hNative:HasDerivAt Xi rhs u:=(hasDerivAt_offset hJet).congr_deriv hL
  let clock:=fun z=>time tinObs (Scales.tau q L n) z/τ
  have hClockAt:clock sObs=u:=by dsimp only [clock,u];rw [hObs]
  have hClock:HasDerivAt clock (Scales.tau q L n/τ) sObs:=by
    convert! (((hasDerivAt_id sObs).const_mul (Scales.tau q L n)).const_add tinObs).div_const τ using 1
    simp only [mul_one]
  have hPath:(fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).2.2)=
      fun z=>Xi (clock z):=by
    funext z
    change (CenteredChart.axesCLM (fun i=>center (density d 1
      (μ j i (time tinObs (Scales.tau q L n) z))))).2=
      (CenteredChart.axesCLM (fun i=>center (density d 1
        (μ j i (time 0 τ (clock z)))))).2
    have hz:time 0 τ (clock z)=time tinObs (Scales.tau q L n) z:=by
      dsimp only [clock,time]
      rw [zero_add,mul_div_cancel₀ _ hτ.ne']
    rw [hz]
  have hAt:HasDerivAt Xi rhs (clock sObs):=by rw [hClockAt];exact hNative
  have hObserved:HasDerivAt
      (fun z=>(actualParameters q L μ j Φ (time tinObs (Scales.tau q L n) z)).2.2)
      ((Scales.tau q L n/τ) • rhs) sObs:=by
    rw [hPath]
    exact hAt.scomp sObs hClock
  exact ⟨hRaw,hNative,hNative.deriv,hObserved,hObserved.deriv⟩



set_option autoImplicit false
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedRelativePhaseC1
open scoped ENNReal Topology

private theorem phase_add (p:Parameters) (H K:Plane→Plane):
    SourcePhaseProjection.projected p (H+K)=
      SourcePhaseProjection.projected p H+SourcePhaseProjection.projected p K:=by
  unfold SourcePhaseProjection.projected
  rw [show (fun i=>(H+K) (inverseConfiguration p i))=
      (fun i=>H (inverseConfiguration p i))+(fun i=>K (inverseConfiguration p i)) from rfl,
    map_add,SourcePhaseProjection.angular_add]

private theorem coarse_geometry_at
    {q L δ T t κ Λ J R M C τStar ηGraph:ℝ}
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (_hδmax:δ≤1/64)
    (hNumeric:Scales.h L/2≤δ) (hEnd:T≤1) (hκ:0<κ) (hηGraphmax:ηGraph<1/128)
    {n:ℕ} {N:Fin 2→ℕ} (hnN:∀h,n≤N h) (j:Fin n)
    (hη:Scales.eta q L j<ηGraph)
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h,∀k≤N h,∀i,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h))
    (h1:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) ⊤ volume)
    (hpos:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)
    (hmass:∀h,∀k≤N h,∀i,(∫x:Plane,μ0 h k i x)=1)
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hDonor:∀i,HierarchyMatchedLowerGradientBoundC1.DonorData
      (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) (τStar:=τStar)
      hκ N strength μ j i (G i))
    (ht:t∈Ioo (0:ℝ) T) (hClock:t/Scales.tau q L j≤τStar)
    (Φ:Fin 2→ℝ→ℝ) (Z:Fin 2→Plane)
    (hcarrier:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0)
    (hParam:∀h,(actualParameters q L (μ h) j (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ h) t)):
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    (∀h i,centers (μ h j) i t∈Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)) ∧
    (∀h i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (center (density (Scales.d q L j) 1 (μ h j i t)))
        (2*Scales.eta q L j)→density (Scales.d q L j) 1 (μ h j i t) x=0) ∧
    (∀h i k,k≠i→(1/2:ℝ)≤‖center (density (Scales.d q L j) 1 (μ h j i t))-
      center (density (Scales.d q L j) 1 (μ h j k t))‖) ∧
    8*Scales.a q L j<δ*Scales.R L j:=by
  have hjN (h:Fin 2):j.val≤N h:=j.isLt.le.trans (hnN h)
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hEnd⟩
  have hd:0<Scales.d q L j:=Scales.d_pos q L j
  have hτ:0<Scales.tau q L j:=Scales.tau_pos q L j
  have hηp:0<Scales.eta q L j:=Scales.eta_pos q L j
  have hηSmall:Scales.eta q L j<1/128:=hη.trans hηGraphmax
  have hTime:time 0 (Scales.tau q L j) (t/Scales.tau q L j)=t:=by
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hCurrent1 (h:Fin 2) (i:Fin 4):MemLp (μ h j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h j (hjN h) i)
      (h1 h j (hjN h) i) t ht1).1
  have hCurrentTop (h:Fin 2) (i:Fin 4):MemLp (μ h j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h j (hjN h) i)
      (hTop h j (hjN h) i) t ht1).1
  have hProb (h:Fin 2) (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    ((hflow h).inverse_at t ht1) (htr h j (hjN h) i t ht1)
    (memLp_one_iff_integrable.mp (h1 h j (hjN h) i)) (hpos h j (hjN h) i)
  have hMass (h:Fin 2) (i:Fin 4):(∫x:Plane,μ h j i t x)=1:=
    (hProb h i).2.2.trans (hmass h j (hjN h) i)
  have hMom (h:Fin 2) (i:Fin 4):=SourceProbabilityMoments.centroid hd (hCurrentTop h i)
    (hcarrier h j (hjN h) i)
  have hCenters (h:Fin 2) (i:Fin 4):centers (μ h j) i t∈
      Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hCurrent1 h i) (hCurrentTop h i)
      (hProb h i).2.1 (hMass h i) (mul_nonneg hδ.le (Scales.R_pos L j).le)
      (hcarrier h j (hjN h) i)).2.2
  have hCore (h:Fin 2) (i:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (center (density (Scales.d q L j) 1 (μ h j i t)))
        (2*Scales.eta q L j)→density (Scales.d q L j) 1 (μ h j i t) x=0:=by
    let τ:=Scales.tau q L j
    let η:=Scales.eta q L j
    let ν:=fun h i s=>density (Scales.d q L j) 1 (μ h j i (time 0 τ s))
    have hs:t/τ∈Icc (0:ℝ) (min (T/τ) τStar):=
      ⟨div_nonneg ht.1.le hτ.le,le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2.le) hClock⟩
    have hN1:MemLp (ν h i (t/τ)) 1 volume:=by
      simpa only [ν,τ,hTime] using SpatialLpScaling.memLp_density hd 1 (hCurrent1 h i)
    have hNpos:∀ᵐx∂(volume:Measure Plane),0≤ν h i (t/τ) x:=by
      have hh:=(SourceProbabilityMoments.probability hd (hCurrent1 h i) (hCurrentTop h i)
        (hProb h i).2.1 (hMass h i) (hcarrier h j (hjN h) i)).2.2.1
      simpa only [ν,τ,hTime] using hh
    have hEvolution:=(hDonor i).1.1 h
    have hProps:=hEvolution.2.2.2.2.2.2.2 ⟨t/τ,hs⟩
    have hEss:SourceEssentialSupport.essentialSupport (ν h i (t/τ))⊆
        Metric.ball (MaterialDiskForcingTime.firstMoment (ν h i) (t/τ)) (2*η):=
      hProps.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hh:∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (center (ν h i (t/τ))) (2*η)→ν h i (t/τ) x=0:=by
      filter_upwards [SourceEssentialSupport.ae_zero_outside hN1.aestronglyMeasurable hNpos] with x hx
      intro hout
      apply hx
      intro hin
      exact hout (hEss hin)
    simpa only [ν,τ,hTime,η] using hh
  have hGap (h:Fin 2) (i k:Fin 4) (hki:k≠i):(1/2:ℝ)≤
      ‖center (density (Scales.d q L j) 1 (μ h j i t))-
        center (density (Scales.d q L j) 1 (μ h j k t))‖:=by
    let p:=actualParameters q L (μ h) j (Φ h) t
    let y:=fun i=>center (density (Scales.d q L j) 1 (μ h j i t))
    have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [(hParam h).1.1.1],by linarith only [(hParam h).1.1.2]⟩
    have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [(hParam h).1.2.1.1],(hParam h).1.2.1.2⟩
    have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [(hParam h).1.2.2.1],(hParam h).1.2.2.2⟩
    have hRec:=OffsetErrors.configuration_reconstruction y
    rw [(hParam h).2.2] at hRec
    have hi:=congrFun hRec i
    have hk:=congrFun hRec k
    have he:y i-y k=inverseConfiguration p i-inverseConfiguration p k:=by
      rw [←hi,←hk]
      exact add_sub_add_left_eq_sub _ _ _
    rw [he]
    exact (CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
      hA hU hV (hParam h).2.1).2.2 i k hki.symm
  have hrl:2*Scales.eta q L j≤(1/2:ℝ)/8:=by linarith only [hηSmall]
  have hMacroSize:Scales.d q L j≤2*δ*Scales.R L j:=by
    have hdR:=NonselfCentroidBallSpatial.d_le_h_mul_radius hq (Scales.L_pos_of_log_eight_le hL).le j
    have hm:=mul_le_mul_of_nonneg_right hNumeric (Scales.R_pos L j).le
    linarith only [hdR,hm]
  have hEight:8*Scales.a q L j<δ*Scales.R L j:=by
    have hh:=mul_lt_mul_of_pos_left hηSmall hd
    change 8*(Scales.d q L j*Scales.eta q L j)<δ*Scales.R L j
    have hδR:0<δ*Scales.R L j:=mul_pos hδ (Scales.R_pos L j)
    nlinarith only [hh,hMacroSize,hδR]
  exact ⟨hMom,hCenters,hCore,hGap,hEight⟩

private theorem common_phase_split (q L τ d u:ℝ) {j n N:ℕ} (hjn:j≤n) (hnN:n≤N)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (m:Plane) (p:Parameters):
    SourcePhaseProjection.projected p (centered 0 τ d (lower q L j strength μ) u m)+
      SourcePhaseProjection.projected p (centered 0 τ d (upper q L N j strength μ) u m)=
    SourcePhaseProjection.projected p (centered 0 τ d (commonLower q L n j strength μ) u m)+
      SourcePhaseProjection.projected p (if j<n then centered 0 τ d
        (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0)+
      SourcePhaseProjection.projected p (centered 0 τ d (upper q L N n strength μ) u m):=by
  let V:=fun t x=>HierarchyExteriorFiniteGradient.field q L N j strength (fun k i=>μ k i t) x
  have hOld:(centered 0 τ d (lower q L j strength μ) u m)+
      (centered 0 τ d (upper q L N j strength μ) u m)=centered 0 τ d V u m:=by
    funext x
    dsimp only [V,centered,Pi.add_apply]
    rw [HierarchyNormalizedRemoteSplit.physical_split q L (hjn.trans hnN),
      HierarchyNormalizedRemoteSplit.physical_split q L (hjn.trans hnN),add_sub_add_comm,smul_add]
  have hNew:centered 0 τ d V u m=
      centered 0 τ d (commonLower q L n j strength μ) u m+
      (if j<n then centered 0 τ d
        (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ k i t) n x) u m else 0)+
      centered 0 τ d (upper q L N n strength μ) u m:=by
    funext x
    have hh:=HierarchyCommonObserverRemoteSplit.centered_split q L 0 τ d hjn hnN strength μ u m x
    by_cases hlt:j<n
    · simpa only [V,if_pos hlt,Pi.add_apply] using hh
    · simpa only [V,if_neg hlt,Pi.add_apply,Pi.zero_apply] using hh
  rw [←phase_add,hOld,hNew,phase_add,phase_add]

def ObservedPhaseData (q L _T t tinObs sObs Clinear Cquad Cres:ℝ) (j n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let Δnative:=fun s=>Θ 1 s-Θ 0 s
  let Δobserved:=fun s=>Φ 1 (time tinObs (Scales.tau q L n) s)-Φ 0 (time tinObs (Scales.tau q L n) s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Pc:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (commonLower q L n j strength (μ h)) u (m h))
  let Pn:=fun h=>SourcePhaseProjection.projected (p h) (if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0)
  let Pu:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (upper q L N n strength (μ h)) u (m h))
  let PlOld:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (lower q L j strength (μ h)) u (m h))
  let PuOld:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (upper q L N j strength (μ h)) u (m h))
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let E:=fun h=>(1024/(1/2:ℝ)^3+SourceExteriorNormIdentification.hessianNorm
    (2*(2*Scales.eta q L j)) (centers (ν h)) (Vn h) u)*(∑i,variance (ν h i u))
  let quad:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let patchDelta:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let residual:=quad+(Pc 1-Pc 0)+(Pn 1-Pn 0)+(Pu 1-Pu 0)+patchDelta
  let oldResidual:=quad+(PlOld 1-PlOld 0)+(PuOld 1-PuOld 0)+patchDelta
  let cols:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let rate:=cols+residual
  let rho:=Scales.tau q L n/τ
  let B:=Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
      SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
    |PlOld 1-PlOld 0|+|PuOld 1-PuOld 0|+Cres*(E 1+E 0)
  (∀h,p h=actualParameters q L (μ h) j (Φ h) t) ∧
  |SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear ∧
  |SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear ∧
  |SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear ∧
  residual=oldResidual ∧ HasDerivAt Δnative rate u ∧ deriv Δnative u=rate ∧
  HasDerivAt Δobserved (rho*rate) sObs ∧ deriv Δobserved sObs=rho*rate ∧
  |residual|≤B ∧ |rho*residual|≤rho*B

private theorem phase_difference_from_geometry_at
    {q L δ T t tinObs sObs Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ:ℝ}
    {n N:ℕ} (hnN:n≤N) (j:Fin n) (hηSmall:Scales.eta q L j<1/128)
    {Ω:Fin 2→ℝ→Plane→ℝ} (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t)
    (Φ:Fin 2→ℝ→ℝ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ)
    (Z:Fin 2→Plane)
    (hcarrier:∀h,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0)
    (hGeo:
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    (∀h i,centers (μ h j) i t∈Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)) ∧
    (∀h i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (center (density (Scales.d q L j) 1 (μ h j i t)))
        (2*Scales.eta q L j)→density (Scales.d q L j) 1 (μ h j i t) x=0) ∧
    (∀h i k,k≠i→(1/2:ℝ)≤‖center (density (Scales.d q L j) 1 (μ h j i t))-
      center (density (Scales.d q L j) 1 (μ h j k t))‖) ∧
    8*Scales.a q L j<δ*Scales.R L j):
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ ∧
    ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ Φ:=by
  refine ⟨hGeo.1,hGiven,?_⟩
  dsimp only [ObservedPhaseData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let Δnative:=fun s=>Θ 1 s-Θ 0 s
  let Δobserved:=fun s=>Φ 1 (time tinObs (Scales.tau q L n) s)-Φ 0 (time tinObs (Scales.tau q L n) s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Pc:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (commonLower q L n j strength (μ h)) u (m h))
  let Pn:=fun h=>SourcePhaseProjection.projected (p h) (if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0)
  let Pu:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (upper q L N n strength (μ h)) u (m h))
  let PlOld:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (lower q L j strength (μ h)) u (m h))
  let PuOld:=fun h=>SourcePhaseProjection.projected (p h)
    (centered 0 τ d (upper q L N j strength (μ h)) u (m h))
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let E:=fun h=>(1024/(1/2:ℝ)^3+SourceExteriorNormIdentification.hessianNorm
    (2*(2*Scales.eta q L j)) (centers (ν h)) (Vn h) u)*(∑i,variance (ν h i u))
  let quad:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let patchDelta:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let residual:=quad+(Pc 1-Pc 0)+(Pn 1-Pn 0)+(Pu 1-Pu 0)+patchDelta
  let oldResidual:=quad+(PlOld 1-PlOld 0)+(PuOld 1-PuOld 0)+patchDelta
  let cols:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let rate:=cols+residual
  let rho:=Scales.tau q L n/τ
  let B:=Cquad*((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
    ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
      SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖)+
    |PlOld 1-PlOld 0|+|PuOld 1-PuOld 0|+Cres*(E 1+E 0)
  have hτ:0<τ:=Scales.tau_pos q L j
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hTime':time 0 (Scales.tau q L j) u=t:=hTime
  have hu:u∈Ioo (0:ℝ) (T/τ):=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hrl:2*Scales.eta q L j≤(1/2:ℝ)/8:=by linarith only [hηSmall]
  have hMargin:4*(d*(2*Scales.eta q L j))<δ*Scales.R L j:=by
    calc
      _=8*Scales.a q L j:=by dsimp only [d,Scales.a];ring
      _<δ*Scales.R L j:=hGeo.2.2.2.2
  have hQuery:=hGiven.2.1.2.2.2.2 u (by simpa only [zero_div,neg_zero] using hu) Z
    (2*Scales.eta q L j) (1/2) (mul_pos (by norm_num) (Scales.eta_pos q L j)) (by norm_num) hrl hMargin
    (by simpa only [hTime'] using hcarrier)
    (by simpa only [hTime'] using hGeo.2.1)
    (by simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime'] using hGeo.2.2.1)
    (by simpa only [SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,hTime'] using hGeo.2.2.2.1)
  have hId (h:Fin 2):p h=actualParameters q L (μ h) j (Φ h) t:=by
    dsimp only [p,γ,y,ν,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,Θ,actualParameters]
    rw [hTime]
  have hA:|SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1|≤Clinear:=hQuery.2.1
  have hU:|SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1|≤Clinear:=hQuery.2.2.1
  have hV:|SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1|≤Clinear:=hQuery.2.2.2.1
  have hSplit (h:Fin 2):PlOld h+PuOld h=Pc h+Pn h+Pu h:=
    common_phase_split q L τ d u j.isLt.le hnN (μ h) (m h) (p h)
  have hResidual:residual=oldResidual:=by
    have hs1:=hSplit 1
    have hs0:=hSplit 0
    dsimp only [residual,oldResidual]
    calc
      _=quad+((Pc 1+Pn 1+Pu 1)-(Pc 0+Pn 0+Pu 0))+patchDelta:=by ring
      _=quad+((PlOld 1+PuOld 1)-(PlOld 0+PuOld 0))+patchDelta:=by rw [←hs1,←hs0]
      _=_:=by ring
  have hNative:HasDerivAt Δnative rate u:=by
    apply hQuery.2.2.2.2.1.congr_deriv
    change cols+oldResidual=rate
    rw [←hResidual]
  have hBound:|residual|≤B:=by
    rw [hResidual]
    exact hQuery.2.2.2.2.2.2
  let clock:=fun z=>time tinObs (Scales.tau q L n) z/τ
  have hClockAt:clock sObs=u:=by dsimp only [clock,u];rw [hObs]
  have hClock:HasDerivAt clock (Scales.tau q L n/τ) sObs:=by
    convert! (((hasDerivAt_id sObs).const_mul (Scales.tau q L n)).const_add tinObs).div_const τ using 1
    simp only [mul_one]
  have hPath:Δobserved=fun z=>Δnative (clock z):=by
    funext z
    have hz:time 0 τ (clock z)=time tinObs (Scales.tau q L n) z:=by
      dsimp only [clock,time]
      rw [zero_add,mul_div_cancel₀ _ hτ.ne']
    dsimp only [Δobserved,Δnative,Θ]
    rw [hz]
  have hAt:HasDerivAt Δnative rate (clock sObs):=by rw [hClockAt];exact hNative
  have hObserved:HasDerivAt Δobserved (rho*rate) sObs:=by
    rw [hPath]
    have hh:HasDerivAt (fun z=>Δnative (clock z)) (rate*(Scales.tau q L n/τ)) sObs:=
      hAt.comp sObs hClock
    apply hh.congr_deriv
    exact mul_comm _ _
  have hRho:0≤rho:=(div_pos (Scales.tau_pos q L n) hτ).le
  have hObservedBound:|rho*residual|≤rho*B:=by
    rw [abs_mul,abs_of_nonneg hRho]
    exact mul_le_mul_of_nonneg_left hBound hRho
  exact ⟨hId,hA,hU,hV,hResidual,hNative,hNative.deriv,hObserved,hObserved.deriv,hBound,hObservedBound⟩



open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open CanonicalSpatialRescaling CorrectedEnergyStatic Vortex ConfigurationField FullChartSmooth
open HierarchyNormalizedRemoteSplit HierarchyCommonObserverRemoteSplit
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedRelativePhaseC1
open scoped ENNReal Topology

def ObservedFullData (q L t tinObs sObs:ℝ) (j n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  (∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u j N (Ω h) (μ h)) ∧
  (∀h i,Integrable (fun x:Plane=>ν h i u x*‖x-centers (ν h) i u‖^2) volume) ∧
  (∀h,HasDerivAt (fun z=>(path h z).1) (rho • Q h) sObs ∧
    deriv (fun z=>(path h z).1) sObs=rho • Q h) ∧
  (∀h,HasDerivAt (fun z=>(path h z).2.2) (rho • Xr h) sObs ∧
    deriv (fun z=>(path h z).2.2) sObs=rho • Xr h) ∧
  HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs ∧
    deriv (fun z=>path 1 z-path 0 z) sObs=rho • fullRhs

private theorem observed_full_difference_at
    {q L δ T t tinObs sObs κ Λ J R M C τStar ηGraph Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ:ℝ}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hNumeric:Scales.h L/2≤δ)
    (_hT:0<T) (hEnd:T≤1) (hκ:0<κ) (hηGraphmax:ηGraph<1/128)
    {n N:ℕ} (hnN:n≤N) (j:Fin n) (hη:Scales.eta q L j<ηGraph)
    {Ω:Fin 2→ℝ→Plane→ℝ} {Ω0:Fin 2→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h))
    (hΩ1:∀h,MemLp (Ω0 h) 1 volume) (hΩTop:∀h,MemLp (Ω0 h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h,∀k≤N,∀i,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h))
    (hInit:∀h,Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h))
    (h1:∀h,∀k≤N,∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h,∀k≤N,∀i,MemLp (μ0 h k i) ⊤ volume)
    (hpos:∀h,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)
    (hmass:∀h,∀k≤N,∀i,(∫x:Plane,μ0 h k i x)=1)
    (hc:∀h,∀k≤N,∀i,HasCompactSupport (μ0 h k i))
    (hμ:∀h,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ h k i))
      (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)))
    (G:Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hDonor:∀i,HierarchyMatchedLowerGradientBoundC1.DonorData
      (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) (τStar:=τStar)
      hκ (fun _=>N) strength μ j i (G i))
    (ht:t∈Ioo (0:ℝ) T) (hClock:t/Scales.tau q L j≤τStar)
    (hObs:time tinObs (Scales.tau q L n) sObs=t) (Φ:Fin 2→ℝ→ℝ)
    (hGiven:GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ)
    (Z:Fin 2→Plane)
    (hcarrier:∀h,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0)
    (hParam:∀h,(actualParameters q L (μ h) j (Φ h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ h) t).2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ h) t)):
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ Φ ∧
    ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ Φ ∧
    ObservedFullData q L t tinObs sObs j n N Ω μ Φ:=by
  have hGeo:=coarse_geometry_at hq hL hδ hδmax hNumeric hEnd hκ hηGraphmax
    (N:=fun _=>N) (fun _=>hnN) j hη hflow μ μ0 htr h1 hTop hpos hmass G hDonor
    ht hClock Φ Z hcarrier hParam
  have hPhase:=phase_difference_from_geometry_at hnN j (hη.trans hηGraphmax)
    μ ht hObs Φ hGiven Z hcarrier hGeo
  refine ⟨hGeo.1,hGiven,hPhase.2.2,?_⟩
  dsimp only [ObservedFullData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Q:Fin 2→SourceShapeProjection.Shape:=fun h=>
    (0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2)+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (yc h) (Hc h)+
    SourceOffsetProjection.projected (yc h) (Hn h)+SourceOffsetProjection.projected (yc h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let phaseResidual:=(SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
    (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
    (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
    (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
    (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
  let phaseColumns:=SourcePhaseRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1)+
    SourcePhaseRateDifference.coefficientU (p 1).1 (p 0).1*((p 1).1.2.1-(p 0).1.2.1)+
    SourcePhaseRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)
  let phaseRate:=phaseColumns+phaseResidual
  let rho:=Scales.tau q L n/τ
  let fullRhs:Parameters:=(Q 1-Q 0,(phaseRate,Xr 1-Xr 0))
  let path:=fun h z=>actualParameters q L (μ h) j (Φ h) (time tinObs (Scales.tau q L n) z)
  have hP (h:Fin 2):p h=actualParameters q L (μ h) j (Φ h) t:=(hPhase.2.2).1 h
  have hηSmall:Scales.eta q L j<1/128:=hη.trans hηGraphmax
  have hrl:2*Scales.eta q L j≤(1/2:ℝ)/8:=by linarith only [hηSmall]
  have hMargin:4*(d*(2*Scales.eta q L j))<δ*Scales.R L j:=by
    calc
      _=8*Scales.a q L j:=by dsimp only [d,Scales.a];ring
      _<δ*Scales.R L j:=hGeo.2.2.2.2
  have hShapes (h:Fin 2):=observed_shape_at
    zero_lt_one hq hL hScale hδ hδmax j.isLt.le hnN
    (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ0 h) (htr h) (hInit h)
    (h1 h) (hTop h) (hpos h) (hmass h) (hc h) (hμ h)
    ⟨ht.1,ht.2.trans_le hEnd⟩ hObs (Φ h) (Z h) (hcarrier h) (hGeo.2.1 h)
    (2*Scales.eta q L j) (1/2) (mul_pos (by norm_num) (Scales.eta_pos q L j))
    (by norm_num) hrl hMargin (hGeo.2.2.1 h) (hGeo.2.2.2.1 h)
    (hParam h).1 (hParam h).2.1 (hParam h).2.2
  have hOffsets (h:Fin 2):=observed_offset_at
    zero_lt_one j.isLt.le hnN
    (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ0 h) (htr h) (hInit h)
    (h1 h) (hTop h) (hc h j (j.isLt.le.trans hnN)) (hμ h j (j.isLt.le.trans hnN))
    ⟨ht.1,ht.2.trans_le hEnd⟩ hObs (Φ h)
  have hShape (h:Fin 2):HasDerivAt (fun z=>(path h z).1) (rho • Q h) sObs:=by
    simpa only [←hP h] using (hShapes h).2.2.2.2.1
  have hOffset (h:Fin 2):HasDerivAt (fun z=>(path h z).2.2) (rho • Xr h) sObs:=
    (hOffsets h).2.2.2.1
  have hPhaseJet:HasDerivAt
      (fun z=>Φ 1 (time tinObs (Scales.tau q L n) z)-Φ 0 (time tinObs (Scales.tau q L n) z))
      (rho*phaseRate) sObs:=(hPhase.2.2).2.2.2.2.2.2.2.1
  have hShapePair:HasDerivAt (fun z=>(path 1 z).1-(path 0 z).1) (rho • (Q 1-Q 0)) sObs:=by
    apply ((hShape 1).sub (hShape 0)).congr_deriv
    exact (smul_sub rho (Q 1) (Q 0)).symm
  have hOffsetPair:HasDerivAt (fun z=>(path 1 z).2.2-(path 0 z).2.2) (rho • (Xr 1-Xr 0)) sObs:=by
    apply ((hOffset 1).sub (hOffset 0)).congr_deriv
    exact (smul_sub rho (Xr 1) (Xr 0)).symm
  have hFull:HasDerivAt (fun z=>path 1 z-path 0 z) (rho • fullRhs) sObs:=
    hShapePair.prodMk (hPhaseJet.prodMk hOffsetPair)
  exact ⟨fun h=>(hShapes h).1,fun h=>(hShapes h).2.1,
    fun h=>⟨hShape h,(hShape h).deriv⟩,fun h=>⟨hOffset h,(hOffset h).deriv⟩,hFull,hFull.deriv⟩



open Set Vortex FullChartSmooth SourceQuadraticOffsetDifference

private def InternalPaymentData (Ccentral CqShape CqPhase:ℝ):Prop:=
    ∀(p₁ p₀:Parameters)(ρ:ℝ),
    p₁.1∈smallSaddleBox→p₀.1∈smallSaddleBox→
    ‖p₁.2.2‖≤1/16→‖p₀.2.2‖≤1/16→0≤ρ→
    let Δ:=‖p₁-p₀‖
    let Q:=(‖p₁.2.2‖+‖p₀.2.2‖)*‖p₁.2.2-p₀.2.2‖+
      ‖p₀.2.2‖^2*‖shapeCoordinates p₁-shapeCoordinates p₀‖
    let A:=SourceCoarseShapeRate.central p₁.1-SourceCoarseShapeRate.central p₀.1
    let E:=SourceQuadraticShapeDifference.coordinateError p₁-
      SourceQuadraticShapeDifference.coordinateError p₀
    let e:=SourceQuadraticPhaseDifference.phaseError p₁-SourceQuadraticPhaseDifference.phaseError p₀
    ‖p₁.2.2-p₀.2.2‖≤Δ ∧ ‖shapeCoordinates p₁-shapeCoordinates p₀‖≤Δ ∧
    0≤Q ∧ Q≤(33/256)*Δ ∧
    ‖A‖≤Ccentral*Δ ∧ ‖E‖≤CqShape*Q ∧ |e|≤CqPhase*Q ∧
    ρ*‖A+E‖≤ρ*(Ccentral*Δ+CqShape*Q) ∧
    ρ*‖A+E‖≤ρ*(Ccentral+(33/256)*CqShape)*Δ ∧
    ρ*|e|≤ρ*CqPhase*Q ∧
    ρ*|e|≤ρ*(33/256)*CqPhase*Δ

private theorem triple_norm_le (S:SourceShapeProjection.Shape) (P:ℝ) (X:Plane):
    ‖((S,(P,X)):Parameters)‖≤‖S‖+|P|+‖X‖:=by
  apply norm_prod_le_iff.mpr
  refine ⟨?_,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · exact (le_add_of_nonneg_right (abs_nonneg P)).trans (le_add_of_nonneg_right (norm_nonneg X))
  · rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (norm_nonneg S)).trans (le_add_of_nonneg_right (norm_nonneg X))
  · exact le_add_of_nonneg_left (add_nonneg (norm_nonneg S) (abs_nonneg P))

private theorem coarse_rhs_at {Ccentral CqShape CqPhase Clinear:ℝ}
    (hStatic:InternalPaymentData Ccentral CqShape CqPhase)
    (p:Fin 2→Parameters) (hp:∀h,(p h).1∈smallSaddleBox) (hξ:∀h,‖(p h).2.2‖≤1/16)
    (gA gU gV:ℝ) (hA:|gA|≤Clinear) (hU:|gU|≤Clinear) (hV:|gV|≤Clinear)
    (Hc Hn Hu:Fin 2→Plane→Plane) (e:Fin 2→ConfigurationField.Configuration):
    let Δ:=‖p 1-p 0‖
    let y:=fun h=>inverseConfiguration (p h)
    let Q:=fun h=>SourceCoarseShapeRate.central (p h).1+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
    let Xr:=fun h=>SourceOffsetProjection.projected (y h) (Hc h)+
      SourceOffsetProjection.projected (y h) (Hn h)+SourceOffsetProjection.projected (y h) (Hu h)+
      SourceOffsetProjection.Loff (e h)
    let phaseColumns:=gA*((p 1).1.1-(p 0).1.1)+gU*((p 1).1.2.1-(p 0).1.2.1)+gV*((p 1).1.2.2-(p 0).1.2.2)
    let phaseRate:=phaseColumns+
      (SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
      (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
      (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
      (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
      (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
    let group:=fun H:Fin 2→Plane→Plane=>
      ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
      |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
      ‖SourceOffsetProjection.projected (y 1) (H 1)-SourceOffsetProjection.projected (y 0) (H 0)‖
    ‖((Q 1-Q 0,(phaseRate,Xr 1-Xr 0)):Parameters)‖≤
      (Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase))*Δ+
      group Hc+group Hn+group Hu+
      ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
      |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
      ‖SourceOffsetProjection.Loff (e 1-e 0)‖:=by
  dsimp only
  let Δ:=‖p 1-p 0‖
  let y:=fun h=>inverseConfiguration (p h)
  let Q:=fun h=>SourceCoarseShapeRate.central (p h).1+
    SourceQuadraticShapeDifference.coordinateError (p h)+
    SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
    SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
  let Xr:=fun h=>SourceOffsetProjection.projected (y h) (Hc h)+
    SourceOffsetProjection.projected (y h) (Hn h)+SourceOffsetProjection.projected (y h) (Hu h)+
    SourceOffsetProjection.Loff (e h)
  let cols:=gA*((p 1).1.1-(p 0).1.1)+gU*((p 1).1.2.1-(p 0).1.2.1)+gV*((p 1).1.2.2-(p 0).1.2.2)
  let A:=SourceCoarseShapeRate.central (p 1).1-SourceCoarseShapeRate.central (p 0).1
  let E:=SourceQuadraticShapeDifference.coordinateError (p 1)-SourceQuadraticShapeDifference.coordinateError (p 0)
  let eq:=SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0)
  let Sc:=SourceShapeProjection.projected (p 1) (Hc 1)-SourceShapeProjection.projected (p 0) (Hc 0)
  let Sn:=SourceShapeProjection.projected (p 1) (Hn 1)-SourceShapeProjection.projected (p 0) (Hn 0)
  let Su:=SourceShapeProjection.projected (p 1) (Hu 1)-SourceShapeProjection.projected (p 0) (Hu 0)
  let Pc:=SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0)
  let Pn:=SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0)
  let Pu:=SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0)
  let Oc:=SourceOffsetProjection.projected (y 1) (Hc 1)-SourceOffsetProjection.projected (y 0) (Hc 0)
  let On:=SourceOffsetProjection.projected (y 1) (Hn 1)-SourceOffsetProjection.projected (y 0) (Hn 0)
  let Ou:=SourceOffsetProjection.projected (y 1) (Hu 1)-SourceOffsetProjection.projected (y 0) (Hu 0)
  let SP:=HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)
  let PP:=HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)
  let XP:=SourceOffsetProjection.Loff (e 1-e 0)
  let cs:=Ccentral+(33/256)*CqShape
  let cp:=3*Clinear+(33/256)*CqPhase
  have hPay:=hStatic (p 1) (p 0) 1 (hp 1) (hp 0) (hξ 1) (hξ 0) zero_le_one
  have hAE:‖A+E‖≤cs*Δ:=by
    simpa only [one_mul] using hPay.2.2.2.2.2.2.2.2.1
  have heq:|eq|≤(33/256)*CqPhase*Δ:=by
    simpa only [one_mul] using hPay.2.2.2.2.2.2.2.2.2.2
  have hCl:0≤Clinear:=(abs_nonneg gA).trans hA
  have hDA:|(p 1).1.1-(p 0).1.1|≤Δ:=
    (norm_fst_le (p 1-p 0).1).trans (norm_fst_le (p 1-p 0))
  have hDU:|(p 1).1.2.1-(p 0).1.2.1|≤Δ:=
    (norm_fst_le (p 1-p 0).1.2).trans ((norm_snd_le (p 1-p 0).1).trans (norm_fst_le (p 1-p 0)))
  have hDV:|(p 1).1.2.2-(p 0).1.2.2|≤Δ:=
    (norm_snd_le (p 1-p 0).1.2).trans ((norm_snd_le (p 1-p 0).1).trans (norm_fst_le (p 1-p 0)))
  have hTermA:|gA*((p 1).1.1-(p 0).1.1)|≤Clinear*Δ:=by
    rw [abs_mul];exact mul_le_mul hA hDA (abs_nonneg _) hCl
  have hTermU:|gU*((p 1).1.2.1-(p 0).1.2.1)|≤Clinear*Δ:=by
    rw [abs_mul];exact mul_le_mul hU hDU (abs_nonneg _) hCl
  have hTermV:|gV*((p 1).1.2.2-(p 0).1.2.2)|≤Clinear*Δ:=by
    rw [abs_mul];exact mul_le_mul hV hDV (abs_nonneg _) hCl
  have hCols:|cols|≤3*Clinear*Δ:=by
    have hh:|cols|≤Clinear*Δ+Clinear*Δ+Clinear*Δ:=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hTermA hTermU)) hTermV)
    exact hh.trans_eq (by ring)
  have hShapeSplit:Q 1-Q 0=(A+E)+Sc+Sn+Su+SP:=by
    simp only [Q,A,E,Sc,Sn,Su,SP,add_sub_add_comm]
  have hOffsetSplit:Xr 1-Xr 0=Oc+On+Ou+XP:=by
    simp only [Xr,Oc,On,Ou,XP,add_sub_add_comm,←map_sub]
  have hS:‖Q 1-Q 0‖≤cs*Δ+‖Sc‖+‖Sn‖+‖Su‖+‖SP‖:=by
    rw [hShapeSplit]
    have h1:‖(A+E)+Sc‖≤cs*Δ+‖Sc‖:=(norm_add_le _ _).trans (add_le_add hAE le_rfl)
    have h2:‖(A+E)+Sc+Sn‖≤cs*Δ+‖Sc‖+‖Sn‖:=(norm_add_le _ _).trans (add_le_add h1 le_rfl)
    have h3:‖(A+E)+Sc+Sn+Su‖≤cs*Δ+‖Sc‖+‖Sn‖+‖Su‖:=(norm_add_le _ _).trans (add_le_add h2 le_rfl)
    exact (norm_add_le _ _).trans (add_le_add h3 le_rfl)
  have hP:|cols+eq+Pc+Pn+Pu+PP|≤cp*Δ+|Pc|+|Pn|+|Pu|+|PP|:=by
    have h0:|cols+eq|≤cp*Δ:=((abs_add_le _ _).trans (add_le_add hCols heq)).trans_eq (by dsimp only [cp];ring)
    have h1:|cols+eq+Pc|≤cp*Δ+|Pc|:=(abs_add_le _ _).trans (add_le_add h0 le_rfl)
    have h2:|cols+eq+Pc+Pn|≤cp*Δ+|Pc|+|Pn|:=(abs_add_le _ _).trans (add_le_add h1 le_rfl)
    have h3:|cols+eq+Pc+Pn+Pu|≤cp*Δ+|Pc|+|Pn|+|Pu|:=(abs_add_le _ _).trans (add_le_add h2 le_rfl)
    exact (abs_add_le _ _).trans (add_le_add h3 le_rfl)
  have hX:‖Xr 1-Xr 0‖≤‖Oc‖+‖On‖+‖Ou‖+‖XP‖:=by
    rw [hOffsetSplit]
    have h1:‖Oc+On+Ou‖≤‖Oc‖+‖On‖+‖Ou‖:=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  have hTotal:= (triple_norm_le (Q 1-Q 0) (cols+eq+Pc+Pn+Pu+PP) (Xr 1-Xr 0)).trans
    (add_le_add (add_le_add hS hP) hX)
  have hCoeff:cs*Δ+cp*Δ=(Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase))*Δ:=by
    dsimp only [cs,cp]
    ring
  calc
    _≤(cs*Δ+‖Sc‖+‖Sn‖+‖Su‖+‖SP‖)+(cp*Δ+|Pc|+|Pn|+|Pu|+|PP|)+
        (‖Oc‖+‖On‖+‖Ou‖+‖XP‖):=hTotal
    _=(cs*Δ+cp*Δ)+(‖Sc‖+|Pc|+‖Oc‖)+(‖Sn‖+|Pn|+‖On‖)+
        (‖Su‖+|Pu|+‖Ou‖)+‖SP‖+|PP|+‖XP‖:=by ac_rfl
    _=_:=by rw [hCoeff]



/-- OUTPUT only: the inherited product norm of the literal coarse RHS.
Every one of the three field groups and all three patch terms remain explicit. -/
def CoarseFullRhsNormCapability (Ccentral CqShape CqPhase:ℝ):Prop:=
  ∀(Clinear:ℝ)
    (p:Fin 2→Parameters) (_hp:∀h,(p h).1∈smallSaddleBox) (_hξ:∀h,‖(p h).2.2‖≤1/16)
    (gA gU gV:ℝ) (_hA:|gA|≤Clinear) (_hU:|gU|≤Clinear) (_hV:|gV|≤Clinear)
    (Hc Hn Hu:Fin 2→Plane→Plane) (e:Fin 2→ConfigurationField.Configuration),
    let Δ:=‖p 1-p 0‖
    let y:=fun h=>inverseConfiguration (p h)
    let Q:=fun h=>SourceCoarseShapeRate.central (p h).1+
      SourceQuadraticShapeDifference.coordinateError (p h)+
      SourceShapeProjection.projected (p h) (Hc h)+SourceShapeProjection.projected (p h) (Hn h)+
      SourceShapeProjection.projected (p h) (Hu h)+HierarchySourceShapeResidualC1.patch (p h) (e h)
    let Xr:=fun h=>SourceOffsetProjection.projected (y h) (Hc h)+
      SourceOffsetProjection.projected (y h) (Hn h)+SourceOffsetProjection.projected (y h) (Hu h)+
      SourceOffsetProjection.Loff (e h)
    let phaseColumns:=gA*((p 1).1.1-(p 0).1.1)+gU*((p 1).1.2.1-(p 0).1.2.1)+gV*((p 1).1.2.2-(p 0).1.2.2)
    let phaseRate:=phaseColumns+
      (SourceQuadraticPhaseDifference.phaseError (p 1)-SourceQuadraticPhaseDifference.phaseError (p 0))+
      (SourcePhaseProjection.projected (p 1) (Hc 1)-SourcePhaseProjection.projected (p 0) (Hc 0))+
      (SourcePhaseProjection.projected (p 1) (Hn 1)-SourcePhaseProjection.projected (p 0) (Hn 0))+
      (SourcePhaseProjection.projected (p 1) (Hu 1)-SourcePhaseProjection.projected (p 0) (Hu 0))+
      (HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0))
    let group:=fun H:Fin 2→Plane→Plane=>
      ‖SourceShapeProjection.projected (p 1) (H 1)-SourceShapeProjection.projected (p 0) (H 0)‖+
      |SourcePhaseProjection.projected (p 1) (H 1)-SourcePhaseProjection.projected (p 0) (H 0)|+
      ‖SourceOffsetProjection.projected (y 1) (H 1)-SourceOffsetProjection.projected (y 0) (H 0)‖
    ‖((Q 1-Q 0,(phaseRate,Xr 1-Xr 0)):Parameters)‖≤
      (Ccentral+3*Clinear+(33/256)*(CqShape+CqPhase))*Δ+
      group Hc+group Hn+group Hu+
      ‖HierarchySourceShapeResidualC1.patch (p 1) (e 1)-HierarchySourceShapeResidualC1.patch (p 0) (e 0)‖+
      |HierarchySourcePhaseResidualC1.patch (p 1) (e 1)-HierarchySourcePhaseResidualC1.patch (p 0) (e 0)|+
      ‖SourceOffsetProjection.Loff (e 1-e 0)‖

private theorem coarse_rhs_export {Ccentral CqShape CqPhase:ℝ}
    (hInternal:CoarseInternalQuadraticCapability Ccentral CqShape CqPhase):
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase:=by
  intro Clinear p hp hξ gA gU gV hA hU hV Hc Hn Hu e
  exact coarse_rhs_at hInternal p hp hξ gA gU gV hA hU hV Hc Hn Hu e

/-- OUTPUT only: genuine coarse equations at any original affine observer age.
All moments, the complete native phase packet and its original absolute-term
bound are retained. Derivatives are asserted only at interior physical times. -/
def CoarseObservedParameterData (q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ:ℝ)
    (n N:ℕ)(Ω:Fin 2→ℝ→Plane→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ):Prop:=
  ∀j:Fin n,∀t∈Ioo (0:ℝ) T,(∀k:Fin n,t/Scales.tau q L k≤τStar)→
    ∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
    (∀h i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
      center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
    GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j)
      Cphase Cres Cquad Clinear Cscaled Cevt rQuiet CpatchQ j N Ω μ (Φ j.castSucc) ∧
    ObservedPhaseData q L T t tinObs sObs Clinear Cquad Cres j n N Ω μ (Φ j.castSucc) ∧
    ObservedFullData q L t tinObs sObs j n N Ω μ (Φ j.castSucc)

def SelectedCoarseComparisonCapability (Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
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
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ

private theorem strengthen {Cfine Csh Cph Caction q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet ηGraph:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hap:0<ap)
    (hCy:1≤Cy) (hCgraph:1≤Cgraph) (hCpatch:1≤Cpatch)
    (hηGraphmax:ηGraph<1/128) (hηGraph:∀j:ℕ,Scales.eta q L j<ηGraph)
    {ε ηQuiet:ℝ} (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hFine:PaidFullGradientCapability Cfine)
    (hOld:SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedCoarseComparisonCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hTransport (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ h k i=0:=by
    fin_cases h
    · exact ⟨hQP.1,hQP.2.2.2.2.2.1,fun k hk i=>⟨(hQP.2.2.2.2.2.2.1 k hk i).1,
        (hQP.2.2.2.2.2.2.1 k hk i).2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hQP.2.2.2.2.2.2.2 k hk i).2⟩
    · exact ⟨hTP.1,hTP.2.2.2.2.2.1,fun k hk i=>⟨(hTP.2.2.2.2.2.2.1 k hk i).1,
        (hTP.2.2.2.2.2.2.1 k hk i).2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hTP.2.2.2.2.2.2.2 k hk i).2⟩
  have hΩtr (h:Fin 2):Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h):=by
    fin_cases h
    · exact hQP.2.1
    · exact hTP.2.1
  have hΩ1 (h:Fin 2):MemLp (Ω0 h) 1 volume:=by
    fin_cases h
    · exact hQP.2.2.1
    · exact hTP.2.2.1
  have hΩTop (h:Fin 2):MemLp (Ω0 h) ⊤ volume:=by
    fin_cases h
    · exact hQP.2.2.2.1
    · exact hTP.2.2.2.1
  have hInit (h:Fin 2):Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h):=by
    fin_cases h
    · exact Eventually.of_forall (fun x=>congrFun hQP.2.2.2.2.1 x)
    · exact Eventually.of_forall (fun x=>congrFun hTP.2.2.2.2.1 x)
  have hCS (h:Fin 2) (j:ℕ) (hj:j≤N) (i:Fin 4):HasCompactSupport (μ0 h j i):=by
    fin_cases h
    · exact (hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1
    · exact (hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1
  have hASM (h:Fin 2) (j:ℕ) (hj:j≤N) (i:Fin 4):
      AEStronglyMeasurable (Function.uncurry (μ h j i))
        (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane)):=by
    fin_cases h
    · exact (hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2
    · exact (hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2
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
  have hMargin:Scales.h L/2≤δ:=by
    have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 0
    have ha:0≤Scales.a q L 0:=(Scales.a_pos q L 0).le
    simp only [Scales.R,Scales.d,Nat.cast_zero,zero_pow (by norm_num:2≠0),mul_zero,Real.exp_zero,Real.one_rpow,mul_one] at hm ha
    nlinarith only [hm,ha,hδ]
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hRaw:=hG.1.1.1
  have hBoxes (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (j:Fin n):
      (actualParameters q L (μ h) j (Φ j.castSucc h) t).1∈smallSaddleBox ∧
      ‖(actualParameters q L (μ h) j (Φ j.castSucc h) t).2.2‖≤1/16:=
    ⟨(hΦ.2.2.1 t ht h j.castSucc).2.1,(hΦ.2.2.1 t ht h j.castSucc).2.2.1⟩
  have hCharts (t:ℝ) (ht:t∈Icc (0:ℝ) T) (h:Fin 2) (j:Fin n):CenteredChart.axesCLM
      (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
        inverseTuple (actualParameters q L (μ h) j (Φ j.castSucc h) t):=
    (hΦ.2.2.1 t ht h j.castSucc).2.2.2
  have hGradient:=hFine q L T (1/4) Λ τStar Cy CphaseLower Ccompare n (fun _=>N) μ Φ G
    hq hNumeric.1 hNumeric.2.1 (zero_le_one.trans hCy)
    (fun j=>(hNumeric.2.2.1 j).2.2.le) hG.2.1 hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun t ht h=>hΦ.2.2.1 t ht h (Fin.last n))
  have hM:0≤7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+
      (1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)):=by positivity
  have hPhasePatch:=coarse_phase_patch_payment (zero_le_one.trans hCy) hM
    (zero_le_one.trans hCgraph) (zero_le_one.trans hCpatch) (fun _=>N) strength
    (fun i=>by fin_cases i <;> norm_num [strength]) μ Φ G hG.2.1
    hRaw.2.2.2.2.2.1 hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBoxes hCharts
  have hRows:CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ
      n N Ω μ Φ:=by
    intro j t ht hClock tinObs sObs hObs
    exact observed_full_difference_at hq hNumeric.1 hNumeric.2.1 hδ hδmax hMargin hT hEnd
      (by norm_num) hηGraphmax hn.le j (hηGraph j)
      (fun h=>(hTransport h).1) hΩtr hΩ1 hΩTop μ μ0
      (fun h k _ i=>(hTransport h).2.1 k i) hInit
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hTransport h).2.2.1 k hk i).2.2.2)
      hCS hASM (G j) (hRaw.1 j) ht (hClock j) hObs (Φ j.castSucc) (hΦ.1 j.castSucc)
      (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
      (fun h k hk i=>hCarrier h t ⟨ht.1.le,ht.2.le⟩ k hk i)
      (fun h=>⟨(hBoxes t ⟨ht.1.le,ht.2.le⟩ h j).1,
        (hBoxes t ⟨ht.1.le,ht.2.le⟩ h j).2,hCharts t ⟨ht.1.le,ht.2.le⟩ h j⟩)
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2,hGradient,hPhasePatch,hRows⟩

private theorem forget {Cfine Csh Cph Caction q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ Cshape:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hNew:SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedCommonProjectionsCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hNew ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  exact hΦ.2.2.2.imp (fun G hG=>⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)

theorem exists_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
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
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT :=by
  obtain ⟨Cfine,hCfine,hFine⟩:=exists_paid_full_gradient
  obtain ⟨Ccentral,CqShape,CqPhase,hCcentral,hCqShape,hCqPhase,hInternal⟩:=exists_coarse_internal_quadratic_payment
  refine ⟨Cfine,hCfine,Ccentral,hCcentral,CqShape,hCqShape,CqPhase,hCqPhase,hInternal,coarse_rhs_export hInternal,?_⟩
  apply (HierarchyQuietSelectedCommonProjectionsC1.exists_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hTop:=hFam.1
  have hLower:=hFam.2.1
  have hInitial:=hFam.2.2.1
  have hAdjacent:=hFam.2.2.2.1
  have hAlignment:=hFam.2.2.2.2.1
  have hComparison:=hFam.2.2.2.2.2.1
  have hPhase:=hFam.2.2.2.2.2.2.1
  have hResidual:=hFam.2.2.2.2.2.2.2.1
  have hRelative:=hFam.2.2.2.2.2.2.2.2.1
  have hGrowth:=hFam.2.2.2.2.2.2.2.2.2.1
  have hScaled:=hFam.2.2.2.2.2.2.2.2.2.2.1
  have hNeutral:=hFam.2.2.2.2.2.2.2.2.2.2.2.1
  have hUpper:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBudget:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaths:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrent:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoordinate:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLowerShape:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphSlope:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCurrentPatch:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQuietStable:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphMaximum:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPrefix:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCommonJets:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCommon:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hηGraphmax:ηGraph<1/128:=by
    have hh:=h9.1.2
    norm_num at hh ⊢
    exact hh
  have hNew:=strengthen hq hδ hδmax hap h3.1 h12.1 h8.1 hηGraphmax
    hLData.2.2.2.2.2.2.2.2.1 degrees hNumeric hQuiet hTop.2.1 hFine hCommon
  exact ⟨hTop,hLower,hInitial,hAdjacent,hAlignment,hComparison,hPhase,hResidual,hRelative,hGrowth,
    hScaled,hNeutral,hUpper,hBudget,hPatch,hPaths,hCurrent,hCoordinate,hLowerShape,hGraphSlope,
    hCurrentPatch,hQuietStable,hGraphMaximum,hPrefix,hCommonJets,forget hNew,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
