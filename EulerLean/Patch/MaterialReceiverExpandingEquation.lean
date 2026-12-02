import EulerLean.Patch.ActualReceiverCenteredPaths
import EulerLean.Patch.SelectedFineTriangularWeightedRemainderC1
import EulerLean.Patch.ActualReceiverInnerForcing
import EulerLean.Patch.QuietReceiverRigidChart

/-! The material expanding equation on the common receiver clock of
printed pp. 53–55. Every spatial term uses the actual transported tags. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialReceiverExpandingEquation
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField HierarchyNormalizedRemoteSplit
open FullChartSmooth SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open TransportMoment SourceQuadraticShapeDifference ActualReceiverCenteredPaths HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1 SelectedFineTriangularComparisonHelper
open scoped ENNReal Topology

/-- The chart projection of a nonself field in the original native
normalization of the centroid velocity equation. -/
def nativeProjection (q L t : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (φ : ℝ → ℝ) (V : ℝ → Plane → Plane) : SourceShapeProjection.Shape :=
  let τ := tau q L k
  let dR := d q L k
  let ν := SourceNormalizationExteriorC1.components 0 τ dR (μ k)
  let y := fun i => ClusterCorrectedTransport.centers ν i (t/τ)
  let m := Vortex.centroid (y 0) (y 1) (y 2) (y 3)
  SourceShapeProjection.projected (actualParameters q L μ k φ t) (centered 0 τ dR V (t/τ) m)

/-- The native normalized field projection in the actual phase equation
is the same four-centroid sample used in the material integral estimate. -/
theorem upper_eq {q L T : ℝ} {N k : ℕ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin 2 → ℝ → ℝ} (hRows : ChartRows q L T k μ Φ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (h : Fin 2) :
    nativeProjection q L t k (μ h) (Φ h) (upper q L N k strength (μ h))=sampledUpper q L t N k (μ h) (Φ h) := by
  let τ := tau q L k
  let dR := d q L k
  let p := actualParameters q L (μ h) k (Φ h) t
  let b := fun i => center (μ h k i t)
  let ν := SourceNormalizationExteriorC1.components 0 τ dR (μ h k)
  let y := fun i => ClusterCorrectedTransport.centers ν i (t/τ)
  let m := Vortex.centroid (y 0) (y 1) (y 2) (y 3)
  let c := SourceRigidResidual.mean b
  let V := upper q L N k strength (μ h)
  have hτ := tau_pos q L k
  have hd : 0 < dR := d_pos q L k
  have hTime : time 0 τ (t/τ)=t := by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hY (i : Fin 4) : y i=center (density dR 1 (μ h k i t)) := by
    change center (density dR 1 (μ h k i (time 0 τ (t/τ))))=_
    rw [hTime]
  have hScaled (i : Fin 4) : y i=dR⁻¹ • b i := (hY i).trans ((hRows t ht h).1 i).2.2
  have hAxes : CenteredChart.axesCLM y=inverseTuple p := by
    have hEq : y=(fun i => center (density dR 1 (μ h k i t))) := funext hY
    rw [hEq]; exact (hRows t ht h).2.2.2
  have hRec := OffsetErrors.configuration_reconstruction y
  rw [hAxes] at hRec
  have hPt (i : Fin 4) : dR • m+dR • inverseConfiguration p i=b i := by
    have hi : m+inverseConfiguration p i=y i := congrFun hRec i
    rw [←smul_add,hi,hScaled,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hMean : m=dR⁻¹ • c := by
    dsimp only [m,c,SourceRigidResidual.mean,Vortex.centroid]
    rw [hScaled 0,hScaled 1,hScaled 2,hScaled 3]
    simp only [div_eq_mul_inv,Complex.real_smul]; ring
  have hc : dR • m=c := by rw [hMean,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  change SourceShapeProjection.jacobian p (CenteredChart.axesCLM (fun i => centered 0 τ dR V (t/τ) m (inverseConfiguration p i)))=
    SourceShapeProjection.jacobian p (CenteredChart.axesCLM (fun i => (τ/dR) • (V t (b i)-V t c)))
  congr 2
  funext i
  rw [centered,hTime,hPt,hc]

/-- The expanding difference of the two physical histories in the
receiver clock, including the inherited entry time. -/
def difference (q L te : ℝ) (k : ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (φ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let t := time te (tau q L k) s
  (actualParameters q L (μ 1) k (φ 1) t).1.2.1-(actualParameters q L (μ 0) k (φ 0) t).1.2.1

/-- Absolute continuity on the closed physical path passes to each
receiver prefix, even when the two event endpoints coincide. -/
theorem difference_ac {q L T te S : ℝ} {k : ℕ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (k+1) → Fin 2 → ℝ → ℝ} (hT : 0 ≤ T) (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L k*S ≤ T)
    (hClosed : ClosedParameterData q L T k μ Φ) :
    AbsolutelyContinuousOnInterval (difference q L te k μ (Φ (Fin.last k))) 0 S := by
  let τ := tau q L k
  let φ := Φ (Fin.last k)
  let P := fun h => actualParameters q L (μ h) k (φ h)
  let D := fun t => P 1 t-P 0 t
  have hτ : 0 < τ := tau_pos q L k
  have hab : te ≤ te+τ*S := le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix := (hClosed (Fin.last k)).2.1.mono (show uIcc te (te+τ*S) ⊆ uIcc (0:ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT]; exact Icc_subset_Icc hte hEnd)
  have hShift : AbsolutelyContinuousOnInterval (fun u => D (te+u)) 0 (τ*S) := by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [D,P,φ,Fin.val_last,add_zero] using hPrefix
  have hPre := ACTimeScaling.precomp_positive_mul (f:=fun u => D (te+u)) (a:=0) (b:=S) hτ (by simpa only [mul_zero] using hShift)
  let lhs := (ContinuousLinearMap.fst ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
  let uv := (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp lhs
  let proj := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp uv
  exact Flow.absolutelyContinuousOnInterval_continuousLinearMap hPre proj

/-- The actual first-moment velocity defect, projected in the signed
saddle shape. It contains both internal averaging and observer error. -/
def patchAt (q L t : ℝ) (k : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (φ : ℝ → ℝ) :
    SourceShapeProjection.Shape :=
  let τ := tau q L k
  let dR := d q L k
  let v := t/τ
  let ν := SourceNormalizationExteriorC1.components 0 τ dR (μ k)
  let un := velocity 0 τ dR (fun z => canonicalVelocity (Ω z))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let e := fun i => deriv (TransportMoment.centroid (ν i)) v-
    PrescribedExteriorTransport.sourcePointVelocity strength (ClusterCorrectedTransport.centers ν) Vn v i
  HierarchySourceShapeResidualC1.patch (actualParameters q L μ k φ t) e

/-- The four comparison terms printed in (5.20) use the quiet expanding
coordinate, the signed offset change, the lower fields, and patch averaging. -/
def comparison (q L te : ℝ) (k : ℕ) (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (φ : Fin 2 → ℝ → ℝ) (s : ℝ) : ℝ :=
  let t := time te (tau q L k) s
  let p := fun h => actualParameters q L (μ h) k (φ h) t
  let V := fun h => nativeProjection q L t k (μ h) (φ h) (lower q L k strength (μ h))
  let rp := fun h => patchAt q L t k (Ω h) (μ h) (φ h)
  let BA := SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1
  let BV := SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1
  (p 0).1.2.1*(BV*((p 1).1.2.2-(p 0).1.2.2)+BA*((p 1).1.1-(p 0).1.1))+
    (coordinateError (p 1)-coordinateError (p 0)).2.1+(V 1-V 0).2.1+(rp 1-rp 0).2.1

/-- The scalar differential equation in (5.22), expressed using the
actual effective rate and both signed physical remainders. -/
theorem equation_at {q L T te S θ s : ℝ} {k N : ℕ} (hk : k ≤ N) (hte : 0 ≤ te)
    (hEnd : te+tau q L k*S ≤ T) {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (k+1) → Fin 2 → ℝ → ℝ} (hRows : ChartRows q L T k μ (Φ (Fin.last k)))
    (hJets : ActualParameterJetsData q L T k N Ω μ Φ) (u : ℝ → VortexState) (φQ : ℝ → ℝ) (hs : s ∈ Ioo (0:ℝ) S) :
    let φ := Φ (Fin.last k)
    let Δ := difference q L te k μ φ
    let rate := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
    let f := ReceiverCoefficient.actualForcing u (timeRatio q L k) (MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ)
    let R := comparison q L te k Ω μ φ s+ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ s
    HasDerivAt Δ (rate s*Δ s+epsilon q L k*f s+R) s := by
  let τ := tau q L k
  let t := time te τ s
  let φ := Φ (Fin.last k)
  let p := fun h => actualParameters q L (μ h) k (φ h) t
  let Δ := difference q L te k μ φ
  let V := fun h => nativeProjection q L t k (μ h) (φ h) (lower q L k strength (μ h))
  let H := fun h => nativeProjection q L t k (μ h) (φ h) (upper q L N k strength (μ h))
  let E := fun h => patchAt q L t k (Ω h) (μ h) (φ h)
  let Q := fun h => coordinateError (p h)
  let BA := SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1
  let BV := SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1
  let P := (p 0).1.2.1*(BV*((p 1).1.2.2-(p 0).1.2.2)+BA*((p 1).1.1-(p 0).1.1))
  have hτ : 0 < τ := tau_pos q L k
  have ht : t ∈ Ioo (0:ℝ) T := ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),
    (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
  have ht' := Ioo_subset_Icc_self ht
  have htri := (fine_triangular_comparison_at hk Ω μ Φ hJets ht (show time te τ s=t from rfl) (fun h => (hRows t ht' h).2)).2
  have hU := htri.2.2.1
  change HasDerivAt Δ (SourceSaddleRateDifference.effectiveRate (p 1).1 (p 0).1*Δ s+P+
    ((Q 1-Q 0)+(V 1-V 0)+(H 1-H 0)+(E 1-E 0)).2.1) s at hU
  have hBox (h : Fin 2) : HierarchySourceCurrentWeightedDefectC1.axes q L k (μ h) t ∈ SourceQuietChartClosure.sourceBox :=
    ⟨p h,(hRows t ht' h).2⟩
  have hSh (h : Fin 2) : (p h).1=ActualReceiverShapeBounds.state q L k (μ h) t := QuietReceiverRigidChart.parameters_shape (φ h) (hBox h)
  have hRate : SourceSaddleRateDifference.effectiveRate (p 1).1 (p 0).1=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0) s := by
    rw [hSh,hSh]; rfl
  have hH (h : Fin 2) : H h=sampledUpper q L t N k (μ h) (φ h) := upper_eq hRows t ht' h
  have hSamp : (H 1-H 0).2.1=ActualReceiverInnerForcing.upperDifference q L te N k μ φ s := by rw [hH,hH]; rfl
  change HasDerivAt Δ (_*Δ s+_+_) s
  convert hU using 1
  rw [hRate]
  change _=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0) s*Δ s+P+
    ((Q 1-Q 0).2.1+(V 1-V 0).2.1+(H 1-H 0).2.1+(E 1-E 0).2.1)
  rw [hSamp]
  change _+_+((P+(Q 1-Q 0).2.1+(V 1-V 0).2.1+(E 1-E 0).2.1)+(_-_))=_
  ring

/-- Endpoint-inclusive integrability of the signed full remainder
follows from the genuine scalar jet and the absolute continuity of the
original material expanding difference. -/
theorem full_remainder {q L T te S θ K a₀ C₀ : ℝ} {k N : ℕ} (hk : k ≤ N) (hT : 0 ≤ T)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L k*S ≤ T)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (k+1) → Fin 2 → ℝ → ℝ} (hRows : ChartRows q L T k μ (Φ (Fin.last k)))
    (hClosed : ClosedParameterData q L T k μ Φ) (hJets : ActualParameterJetsData q L T k N Ω μ Φ)
    (u : ℝ → VortexState) (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (φQ : ℝ → ℝ) :
    let φ := Φ (Fin.last k)
    let Δ := difference q L te k μ φ
    let rate := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
    let f := ReceiverCoefficient.actualForcing u (timeRatio q L k) (MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ)
    let R := fun s => comparison q L te k Ω μ φ s+ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ s
    AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn rate (Icc (0:ℝ) S) ∧ IntegrableOn rate (Icc 0 S) ∧
      IntegrableOn f (Icc 0 S) ∧ IntegrableOn R (Icc 0 S) ∧
      ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Δ (rate s*Δ s+epsilon q L k*f s+R s) s := by
  let τ := tau q L k
  let φ := Φ (Fin.last k)
  let P := fun h s => actualParameters q L (μ h) k (φ h) (time te τ s)
  let Δ := difference q L te k μ φ
  let rate := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let f := ReceiverCoefficient.actualForcing u (timeRatio q L k) (MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ)
  let R := fun s => comparison q L te k Ω μ φ s+ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ s
  have hτ : 0 < τ := tau_pos q L k
  have ht {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : time te τ s ∈ Icc (0:ℝ) T := ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),
    (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hP (h : Fin 2) : ContinuousOn (P h) (Icc (0:ℝ) S) := ((hClosed (Fin.last k)).1 h).2.comp
    (show ContinuousOn (time te τ) (Icc (0:ℝ) S) by unfold time; fun_prop) (fun _ hs => ht hs)
  let shape := fun h s => (P h s).1
  have hSh (h : Fin 2) (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : shape h s=ActualReceiverShapeBounds.state q L k (μ h) (time te τ s) :=
    QuietReceiverRigidChart.parameters_shape _ ⟨P h s,(hRows _ (ht hs) h).2⟩
  have hPair : ContinuousOn (fun s => (shape 1 s,shape 0 s)) (Icc (0:ℝ) S) := (hP 1).fst.prodMk (hP 0).fst
  have hMap : MapsTo (fun s => (shape 1 s,shape 0 s)) (Icc (0:ℝ) S) (smallSaddleBox ×ˢ smallSaddleBox) :=
    fun _ hs => ⟨(hRows _ (ht hs) 1).2.1,(hRows _ (ht hs) 0).2.1⟩
  have hr := SourceSaddleRateDifference.continuousOn_effectiveRate.comp hPair hMap
  have hRate : ContinuousOn rate (Icc (0:ℝ) S) := hr.congr (fun s hs => by
    change rate s=SourceSaddleRateDifference.effectiveRate (shape 1 s) (shape 0 s)
    rw [hSh 1 s hs,hSh 0 s hs]; rfl)
  have hF : ContinuousOn f (Icc (0:ℝ) S) := (ReceiverCoefficient.continuousOn_actualForcing ha₀ (timeRatio_pos q L k)
    (fun t hw => (hSource.1 t hw).2) _).mono (fun _ hs => hs.1)
  have hAC : AbsolutelyContinuousOnInterval Δ 0 S := difference_ac hT hte hS hEnd hClosed
  have hD : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Δ (rate s*Δ s+epsilon q L k*f s+R s) s :=
    (ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo).mono (fun _ hs => equation_at hk hte hEnd hRows hJets u φQ hs)
  have hDI := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hAC.intervalIntegrable_deriv
  have hLoss : ContinuousOn (fun s => rate s*Δ s+epsilon q L k*f s) (Icc (0:ℝ) S) :=
    (hRate.mul (hAC.continuousOn.mono Icc_subset_uIcc)).add (hF.const_mul _)
  have hEq : R =ᵐ[(volume : Measure ℝ).restrict (Icc 0 S)] fun s => deriv Δ s-(rate s*Δ s+epsilon q L k*f s) := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hD] with s hs
    rw [hs.deriv,add_sub_cancel_left]
  exact ⟨hAC,hRate,hRate.integrableOn_compact isCompact_Icc,hF.integrableOn_compact isCompact_Icc,
    (hDI.sub (hLoss.integrableOn_compact isCompact_Icc)).congr hEq.symm,hD⟩

end EulerLean.Patch.MaterialReceiverExpandingEquation
