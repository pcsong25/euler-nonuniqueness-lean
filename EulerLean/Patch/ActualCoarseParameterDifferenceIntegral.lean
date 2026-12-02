import EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
import EulerLean.Foundation.FinitePlaneACIntegralEquation

/-! Source46--52. Integrate the SAME physical-zero chart difference.
Actual closed parameter AC and original observed-clock jets supply rate
integrability before FTC. No comparison inequality or new path is input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedCommonProjectionsC1
open scoped Topology

private theorem parameter_integrable {a b : ℝ} (hab : a ≤ b)
    {f v : ℝ → FullChartSmooth.Parameters} (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), HasDerivAt f (v t) t) :
    Integrable v ((volume : Measure ℝ).restrict (Icc a b)) := by
  let Ls : FullChartSmooth.Parameters →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ _ _
  let Lr : FullChartSmooth.Parameters →L[ℝ] (ℝ × Plane) := ContinuousLinearMap.snd ℝ _ _
  let LA := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Ls
  let Luv := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp Ls
  let LU := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Luv
  let LV := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Luv
  let Lθ := (ContinuousLinearMap.fst ℝ ℝ Plane).comp Lr
  let Lξ := (ContinuousLinearMap.snd ℝ ℝ Plane).comp Lr
  have hs (A : FullChartSmooth.Parameters →L[ℝ] ℝ) := FinitePlaneACIntegralEquation.scalar_integrable hab
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf A)
    (hd.mono (fun t ht => A.hasFDerivAt.comp_hasDerivAt t ht))
  have hξ := FinitePlaneACIntegralEquation.plane_integrable hab
    (Flow.absolutelyContinuousOnInterval_continuousLinearMap hf Lξ)
    (hd.mono (fun t ht => Lξ.hasFDerivAt.comp_hasDerivAt t ht))
  have hI := ((hs LA).prodMk ((hs LU).prodMk (hs LV))).prodMk ((hs Lθ).prodMk hξ)
  convert! hI using 1

/-- The literal difference of the two original normalized chart paths. -/
def difference (q L : ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (j : ℕ)
    (Φ : Fin 2 → ℝ → ℝ) (t : ℝ) : FullChartSmooth.Parameters :=
  actualParameters q L (μ 1) j (Φ 1) t-actualParameters q L (μ 0) j (Φ 0) t

/-- The actual rate in the common index-n clock, at original physical t. -/
def rate (q L : ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (n j : ℕ)
    (Φ : Fin 2 → ℝ → ℝ) (t : ℝ) : FullChartSmooth.Parameters :=
  Scales.tau q L n • deriv (difference q L μ j Φ) t

/-- The supplied jets are the previously proved actual Euler/chart jets,
not a desired comparison law. Inverting their positive clock gives the
genuine physical derivative without changing either phase witness. -/
theorem physical_jet {q L T : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (j : Fin (n+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (difference q L μ j (Φ j)) (deriv (difference q L μ j (Φ j)) t) t := by
  let τ := Scales.tau q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hTime : time 0 τ (t/τ)=t := by dsimp only [time]; rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hPair := ((hJets j t ht).2 0 (t/τ) hTime).2.1
  let P := fun z => difference q L μ j (Φ j) (time 0 τ z)
  change HasDerivAt P _ (t/τ) at hPair
  have hBack := hPair.differentiableAt.comp t (differentiableAt_id.div_const τ)
  have hEq : (fun z => P (z/τ))=difference q L μ j (Φ j) := by
    funext z
    dsimp only [P]
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  change DifferentiableAt ℝ (fun z => P (z/τ)) t at hBack
  rw [hEq] at hBack
  exact hBack.hasDerivAt

/-- The same physical derivative is the original affine observed-clock rate. -/
theorem observed_jet {q L T tin s : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (j : Fin (n+1)) (ht : time tin (Scales.tau q L n) s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun z => difference q L μ j (Φ j) (time tin (Scales.tau q L n) z))
      (rate q L μ n j (Φ j) (time tin (Scales.tau q L n) s)) s := by
  have hP := physical_jet hJets j ht
  have hClock : HasDerivAt (fun z => time tin (Scales.tau q L n) z) (Scales.tau q L n) s := by
    simpa only [time,mul_one,id_eq] using ((hasDerivAt_id s).const_mul (Scales.tau q L n)).const_add tin
  exact hP.scomp s hClock

/-- The actual native coupled chart RHS: internal, common larger sources,
observed nth source, full upper tail, phase columns and patch residuals.
This is the literal RHS already proved in ObservedFullData. -/
def coupledRhs (q L t : ℝ) (j n N : ℕ) (Ω : Fin 2 → ℝ → Plane → ℝ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin 2 → ℝ → ℝ) : FullChartSmooth.Parameters :=

  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h j)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h s i=>centers (ν h) i s
  let γ:=fun h s=>CenteredChart.axesCLM (y h s)
  let Θ:=fun h s=>Φ h (time 0 τ s)
  let p:Fin 2→FullChartSmooth.Parameters:=fun h=>
    ((Intrinsic.A (γ h u).1.1 (γ h u).1.2,ActualSaddle.U (γ h u).1.1 (γ h u).1.2,
      ActualSaddle.V (γ h u).1.1 (γ h u).1.2),(Θ h u,(γ h u).2))
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let yc:=fun h i=>y h u i-m h
  let Hc:=fun h=>centered 0 τ d (HierarchyCommonObserverRemoteSplit.commonLower q L n j strength (μ h)) u (m h)
  let Hn:=fun h=>if j<n then centered 0 τ d
    (fun t x=>HierarchyVelocitySplitting.configuration q L strength (fun k i=>μ h k i t) n x) u (m h) else 0
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (TransportMoment.centroid (ν h i)) u-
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

  (Q 1-Q 0,(phaseRate,Xr 1-Xr 0))

/-- Uniqueness of the genuine derivative identifies the physical rate
with the SAME explicit coupled Euler/chart RHS and exact clock ratio. -/
theorem rate_eq_coupledRhs {q L T t tin s : ℝ} {n N : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (j : Fin (n+1)) (ht : t ∈ Ioo (0:ℝ) T) (hTime : time tin (Scales.tau q L n) s=t)
    (hData : HierarchyQuietSelectedCoarseComparisonC1.ObservedFullData q L t tin s j n N Ω μ (Φ j)) :
    rate q L μ n j (Φ j) t=(Scales.tau q L n/Scales.tau q L j) • coupledRhs q L t j n N Ω μ (Φ j) := by
  have hObs := observed_jet (tin:=tin) (s:=s) hJets j (by rw [hTime]; exact ht)
  rw [hTime] at hObs
  have hh := hObs.deriv.symm.trans hData.2.2.2.2.2
  exact hh

/-- Closed regularity and the true jets give L1 of the actual common-clock
rate FIRST, then FTC and its integral norm comparison between ANY two
closed physical times, including a point interval and both slab endpoints. -/
theorem integral_row {q L T : ℝ} {n N : ℕ} (hT : 0 ≤ T)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ) (j : Fin (n+1)) :
    let D := difference q L μ j (Φ j)
    let F := rate q L μ n j (Φ j)
    AbsolutelyContinuousOnInterval D 0 T ∧ Integrable F ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
    ∀ a ∈ Icc (0:ℝ) T, ∀ b ∈ Icc a T,
      IntervalIntegrable F volume a b ∧
      (∫ t in a..b, F t)=Scales.tau q L n • (D b-D a) ∧
      D b=D a+(Scales.tau q L n)⁻¹ • ∫ t in a..b, F t ∧
      ‖D b‖ ≤ ‖D a‖+(Scales.tau q L n)⁻¹*(∫ t in a..b, ‖F t‖) := by
  dsimp only
  let D := difference q L μ j (Φ j)
  let F := rate q L μ n j (Φ j)
  have hAC : AbsolutelyContinuousOnInterval D 0 T := (hClosed j).2.1
  have hd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), HasDerivAt D (deriv D t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact physical_jet hJets j ht
  have hI := parameter_integrable hT hAC hd
  have hFI : Integrable F ((volume : Measure ℝ).restrict (Icc 0 T)) := hI.smul (Scales.tau q L n)
  refine ⟨hAC,hFI,?_⟩
  intro a ha b hb
  have hSub : Icc a b ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 hb.2
  have hSmall := hI.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hDI : IntervalIntegrable (deriv D) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr hSmall
  have hFS : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
      (hFI.mono_measure (Measure.restrict_mono hSub le_rfl))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    ((hAC.continuousOn.mono (by simpa only [uIcc_of_le hT] using hSub)))
    (fun t ht => physical_jet hJets j ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩) hDI
  have hEq : (∫ t in a..b, F t)=Scales.tau q L n • (D b-D a) := by
    dsimp only [F,rate]
    rw [intervalIntegral.integral_smul,hFTC]
  have hPos := Scales.tau_pos q L n
  have hBack : D b=D a+(Scales.tau q L n)⁻¹ • ∫ t in a..b, F t := by
    rw [hEq,smul_smul,inv_mul_cancel₀ hPos.ne',one_smul]
    abel
  refine ⟨hFS,hEq,hBack,?_⟩
  calc
    ‖D b‖ ≤ ‖D a‖+‖(Scales.tau q L n)⁻¹ • ∫ t in a..b, F t‖ := hBack.symm ▸ norm_add_le _ _
    _ = ‖D a‖+(Scales.tau q L n)⁻¹*‖∫ t in a..b, F t‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hb.1) (inv_nonneg.mpr hPos.le))

/-- Affine substitution gives the exact integral row on a current common
stopped clock. The entry difference is retained; its age is not reset to
an initial disk, and no temporal jet at either closed endpoint is used. -/
theorem common_clock_row {q L T te S : ℝ} {n N : ℕ} (hT : 0 ≤ T)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ) (j : Fin (n+1))
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (Scales.tau q L n) S ≤ T) :
    let D := difference q L μ j (Φ j)
    let F := fun z => rate q L μ n j (Φ j) (time te (Scales.tau q L n) z)
    ∀ s ∈ Icc (0:ℝ) S, IntervalIntegrable F volume 0 s ∧
      D (time te (Scales.tau q L n) s)=D te+∫ z in 0..s, F z ∧
      ‖D (time te (Scales.tau q L n) s)‖ ≤ ‖D te‖+∫ z in 0..s, ‖F z‖ := by
  dsimp only
  intro s hs
  let τ := Scales.tau q L n
  let D := difference q L μ j (Φ j)
  let F := rate q L μ n j (Φ j)
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hteT : te ∈ Icc (0:ℝ) T :=
    ⟨hte,(le_add_of_nonneg_right (mul_nonneg hτ.le hS)).trans hEnd⟩
  have ht : time te τ s ∈ Icc te T :=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  obtain ⟨_,_,hRow⟩ := integral_row hT hClosed hJets j
  obtain ⟨hFI,hEq,_,_⟩ := hRow te hteT (time te τ s) ht
  change IntervalIntegrable F volume te (time te τ s) at hFI
  have hShift := hFI.comp_add_left te
  have hMul := hShift.comp_mul_left (c:=τ)
  have hObs : IntervalIntegrable (fun z => F (time te τ z)) volume 0 s := by
    simpa only [time,add_sub_cancel_left,sub_self,zero_div,mul_div_cancel_left₀ s hτ.ne'] using hMul
  have hInt : (∫ z in 0..s, F (time te τ z))=D (time te τ s)-D te := by
    change (∫ z in 0..s, F (te+τ*z))=_
    rw [intervalIntegral.integral_comp_add_mul F hτ.ne' te]
    simp only [mul_zero,add_zero]
    change τ⁻¹ • (∫ z in te..time te τ s, F z)=_
    rw [hEq,smul_smul,inv_mul_cancel₀ hτ.ne',one_smul]
  have hBack : D (time te τ s)=D te+∫ z in 0..s, F (time te τ z) := by rw [hInt]; abel
  refine ⟨hObs,hBack,?_⟩
  calc
    ‖D (time te τ s)‖ ≤ ‖D te‖+‖∫ z in 0..s, F (time te τ z)‖ := hBack.symm ▸ norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1)

/-- Integrate the explicit coupled Euler/chart RHS on the current common
stage. Its L1 property follows from the already proved actual parameter
AC, rate identity and affine substitution, rather than an integrability
or comparison certificate. The input is the existing raw equation packet. -/
theorem common_coupled_row {q L T te S : ℝ} {n N : ℕ} (hT : 0 ≤ T)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ} (hClosed : ClosedParameterData q L T n μ Φ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ) (j : Fin (n+1))
    (hObserved : ∀ t ∈ Ioo (0:ℝ) T,
      HierarchyQuietSelectedCoarseComparisonC1.ObservedFullData q L t 0 (t/Scales.tau q L n) j n N Ω μ (Φ j))
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : time te (Scales.tau q L n) S ≤ T) :
    let D := difference q L μ j (Φ j)
    let F := fun z => (Scales.tau q L n/Scales.tau q L j) •
      coupledRhs q L (time te (Scales.tau q L n) z) j n N Ω μ (Φ j)
    ∀ s ∈ Icc (0:ℝ) S, IntervalIntegrable F volume 0 s ∧
      D (time te (Scales.tau q L n) s)=D te+∫ z in 0..s, F z ∧
      ‖D (time te (Scales.tau q L n) s)‖ ≤ ‖D te‖+∫ z in 0..s, ‖F z‖ := by
  dsimp only
  intro s hs
  let τ := Scales.tau q L n
  let D := difference q L μ j (Φ j)
  let R := fun z => rate q L μ n j (Φ j) (time te τ z)
  let F := fun z => (τ/Scales.tau q L j) • coupledRhs q L (time te τ z) j n N Ω μ (Φ j)
  have hτ : 0 < τ := Scales.tau_pos q L n
  obtain ⟨hRI,hBack,hNorm⟩ := common_clock_row hT hClosed hJets j hte hS hEnd s hs
  change IntervalIntegrable R volume 0 s at hRI
  have heq : R =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 s)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hPhys : time te τ z ∈ Ioo (0:ℝ) T := by
      constructor
      · exact hte.trans_lt (lt_add_of_pos_right te (mul_pos hτ hz.1))
      · exact (add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hz.2 hτ)).trans_le
          ((add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd)
    have hZero : time 0 τ (time te τ z/τ)=time te τ z := by
      dsimp only [time]
      rw [zero_add,mul_div_cancel₀ _ hτ.ne']
    exact rate_eq_coupledRhs (tin:=0) (s:=time te τ z/τ) hJets j hPhys hZero (hObserved _ hPhys)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at heq
  have hFI : IntervalIntegrable F volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp hRI).congr heq)
  have hSub : Set.uIoc (0:ℝ) s ⊆ Icc (0:ℝ) s := by
    rw [uIoc_of_le hs.1]
    exact Ioc_subset_Icc_self
  have hInt : (∫ z in 0..s, R z)=∫ z in 0..s, F z :=
    intervalIntegral.integral_congr_ae_restrict (heq.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
  have hNInt : (∫ z in 0..s, ‖R z‖)=∫ z in 0..s, ‖F z‖ :=
    intervalIntegral.integral_congr_ae_restrict
      ((heq.mono (fun _ h => congrArg norm h)).filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
  change D (time te τ s)=D te+∫ z in 0..s, R z at hBack
  change ‖D (time te τ s)‖ ≤ ‖D te‖+∫ z in 0..s, ‖R z‖ at hNorm
  rw [hInt] at hBack
  rw [hNInt] at hNorm
  exact ⟨hFI,hBack,hNorm⟩

end EulerLean.Patch.ActualCoarseParameterDifferenceIntegral
