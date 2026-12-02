import EulerLean.Patch.OriginalReceiverStoppedCharts
import EulerLean.Patch.SelectedQuietPhaseDriftC1
import EulerLean.Patch.ReferenceChartUpperGradientProjection
import EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The angular coordinate of the reference configuration on the original
quiet disk history and its inherited physical-time drift, printed pp. 55–58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.QuietReceiverRigidChart
open Set MeasureTheory Euler Vortex Scales Reconstruction ConfigurationField
open CanonicalSpatialRescaling ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyQuietSelectedStableRateC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedLowerCoordinateC1 OriginalReceiverStoppedCharts
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

private theorem exp_eq_of_axes {A U V θ ψ : ℝ} (hA : 0 < A)
    (he : fromSaddle A U V θ=fromSaddle A U V ψ) : Circle.exp θ=Circle.exp ψ := by
  have hθ := FullChartSmooth.fromSaddle_orientation_shift A U V 0 θ
  have hψ := FullChartSmooth.fromSaddle_orientation_shift A U V 0 ψ
  rw [zero_add] at hθ hψ
  have h := congrArg Prod.fst ((hθ.symm.trans he).trans hψ)
  have hz : (fromSaddle A U V 0).1 ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖positive A _ _ 0‖
    rw [positive_norm]
    exact positiveRadius_pos _ _ hA
  have hPhase := mul_right_cancel₀ hz h
  apply Subtype.ext
  simpa only [Circle.coe_exp,phase,mul_comm Complex.I] using hPhase

/-- All original phase witnesses on a shorter stopped interval agree as
real numbers with the quiet lift selected on [0,1]. -/
theorem eq_on {q L δ T Cphase Cres : ℝ} {k N : ℕ} {Ω : ℝ → Plane → ℝ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {φ ψ : ℝ → ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hBox : ∀ t ∈ Icc (0:ℝ) T, axes q L k μ t ∈ SourceQuietChartClosure.sourceBox)
    (hφ : QuietLift q L k μ φ)
    (hψ : PhaseWitnessData q L δ 0 (T/tau q L k) Cphase Cres k N Ω μ ψ) :
    EqOn φ ψ (Icc (0:ℝ) T) := by
  let τ := tau q L k
  have hτ : 0 < τ := tau_pos q L k
  have hEnd : 0+tau q L k*(T/tau q L k)=T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hψc := hψ.2.2.2.2.1
  rw [hEnd] at hψc
  refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
    (hφ.2.1.mono <| Icc_subset_Icc_right hT1) hψc ?_ (a:=0) ⟨le_rfl,hT⟩
    (hφ.2.2.1.trans hψ.2.2.2.2.2.2.1.symm)
  intro t ht
  let γ := axes q L k μ t
  obtain ⟨hU,hV,hA,_,_,_⟩ := SourceQuietChartPaths.coordinates (hBox t ht)
  have hx := hφ.2.2.2 t ⟨ht.1,ht.2.trans hT1⟩
  change γ=FullChartSmooth.inverseTuple ((Intrinsic.A γ.1.1 γ.1.2,
    ContinuousUnstableObservable.value γ.1,CanonicalQuietStopMonitorsC1.stableValue γ.1),(φ t,γ.2)) at hx
  change ContinuousUnstableObservable.value γ.1=_ at hU
  change CanonicalQuietStopMonitorsC1.stableValue γ.1=_ at hV
  rw [hU,hV] at hx
  have hs : t/τ ∈ Icc (-(0/τ)) (T/τ) := by
    simpa only [zero_div,neg_zero,mem_Icc] using And.intro (div_nonneg ht.1 hτ.le)
      ((div_le_div_iff_of_pos_right hτ).mpr ht.2)
  have ht' : time 0 (tau q L k) (t/τ)=t := by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hy := hψ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t/τ) hs
  have hy' : γ=FullChartSmooth.inverseTuple ((Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,
      ActualSaddle.V γ.1.1 γ.1.2),(ψ t,γ.2)) := by
    simpa only [γ,axes,ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,TransportMoment.centroid,
      CorrectedEnergyStatic.center,ht'] using hy
  have hApos : 0 < Intrinsic.A γ.1.1 γ.1.2 := by linarith only [(abs_le.mp hA).1]
  exact exp_eq_of_axes hApos (congrArg Prod.fst (hx.symm.trans hy'))

/-- The reference orientation at entry is the value of the fixed
physical lift. Its deviation from rotation at speed −1 retains the
inherited age and is uniform on every shorter prefix. -/
theorem drift_on_event {q L B δ r C ε η Cphase Cres Cevt Cb T te S : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0 < r) (hrmax : r ≤ 1/16)
    (hC : 1 ≤ C) (hCphase : 0 ≤ Cphase) (hT : 0 < T) (hT1 : T ≤ 1)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ r η (2*C) degrees)
    {N : ℕ} {hq₀ : 1 < q} {eQ : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} (hQuiet : QuietData q L B δ r C N eQ p)
    (hBudget : QuietPatchBudgetData q L δ r (2*C) N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p))
    (hStable : QuietStableData q L (2*C) Cb N (QuietHierarchyInitialCarrier.tag eQ p))
    (hGrowth : QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ p))
    (k : Fin (N+1)) (φ ψ : ℝ → ℝ) (hφ : QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ)
    (hψ : PhaseWitnessData q L δ 0 (T/tau q L k) Cphase Cres k N (eQ p).vorticity
      (QuietHierarchyInitialCarrier.tag eQ p) ψ)
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L k*S ≤ T) :
    let τ := tau q L k
    let w := ReferenceBox.width q L k
    let D := SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cphase Cevt
    ∀ s ∈ Icc (0:ℝ) S, |ψ (time te τ s)-(φ te-s)| ≤ 2*D*w*(1+te/τ+s)^2 := by
  dsimp only
  let τ := tau q L k
  let w := ReferenceBox.width q L k
  let D := SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cphase Cevt
  have hτ : 0 < τ := tau_pos q L k
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  obtain ⟨hD,_,_,hDrift⟩ := SelectedQuietPhaseDriftHelper.quiet_drift hq hδ hδmax hr hrmax hC hCphase hT hT1
    degrees hNumeric hQuiet hBudget hStable hGrowth k ψ hψ
  have hteT : te ≤ T := (le_add_of_nonneg_right (mul_nonneg hτ.le hS)).trans hEnd
  have hEq := eq_on hT.le hT1 (fun t ht => interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t ⟨ht.1,ht.2.trans hT1⟩ k).1)
    hφ hψ (show te ∈ Icc (0:ℝ) T from ⟨hte,hteT⟩)
  let x := te/τ
  have hx : 0 ≤ x := div_nonneg hte hτ.le
  have hxs : x ∈ Icc (0:ℝ) (T/τ) := ⟨hx,(div_le_div_iff_of_pos_right hτ).mpr hteT⟩
  have h0 := hDrift x hxs
  have hxTime : time 0 (tau q L k) x=te := by rw [time,zero_add]; exact mul_div_cancel₀ _ hτ.ne'
  change |ψ (time 0 (tau q L k) x)+x| ≤ D*w*(x+x^2) at h0
  rw [hxTime] at h0
  intro s hs
  let y := x+s
  have hxy : x ≤ y := le_add_of_nonneg_right hs.1
  have hy : 0 ≤ y := hx.trans hxy
  have hyTime : time 0 (tau q L k) y=time te τ s := by
    change 0+τ*(te/τ+s)=te+τ*s
    rw [mul_add,mul_div_cancel₀ _ hτ.ne',zero_add]
  have hyT : τ*y ≤ T := by
    have h := (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd
    simpa only [time,zero_add] using hyTime.le.trans h
  have hys : y ∈ Icc (0:ℝ) (T/τ) := ⟨hy,(le_div_iff₀ hτ).mpr (by simpa only [mul_comm y] using hyT)⟩
  have h1 := hDrift y hys
  change |ψ (time 0 (tau q L k) y)+y| ≤ D*w*(y+y^2) at h1
  rw [hyTime] at h1
  have hp : (y+y^2)+(x+x^2) ≤ 2*(1+x+s)^2 := by
    have hxx := sq_le_sq' (by linarith only [hx,hy] : -y ≤ x) hxy
    dsimp only [y] at *
    nlinarith only [hxx,hxy,hy]
  rw [hEq]
  have he : ψ (time te τ s)-(ψ te-s)=(ψ (time te τ s)+y)-(ψ te+x) := by dsimp only [y]; ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add h1 h0).trans (by
    change D*w*(y+y^2)+D*w*(x+x^2) ≤ 2*D*w*(1+x+s)^2
    calc
      _=D*w*((y+y^2)+(x+x^2)) := by ring
      _≤D*w*(2*(1+x+s)^2) := mul_le_mul_of_nonneg_left hp (mul_nonneg hD.le hw)
      _=_ := by ring))

/-- Inside the original source chart the continuous material observables
are the signed saddle coordinates appearing in the phase equation. -/
theorem parameters_shape {q L t : ℝ} {k : ℕ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (Φ : ℝ → ℝ)
    (h : axes q L k μ t ∈ SourceQuietChartClosure.sourceBox) :
    (actualParameters q L μ k Φ t).1=ActualReceiverShapeBounds.state q L k μ t := by
  obtain ⟨hU,hV,_⟩ := SourceQuietChartPaths.coordinates h
  change (Intrinsic.A _ _,ActualSaddle.U _ _,ActualSaddle.V _ _)=(action q L k μ t,
    ContinuousUnstableObservable.value (axes q L k μ t).1,CanonicalQuietStopMonitorsC1.stableValue (axes q L k μ t).1)
  rw [hU,hV]
  rfl

private theorem distance_to_reference (p q : FullChartSmooth.Parameters) (φ₀ s : ℝ) :
    ‖p-ReferenceChartUpperGradientProjection.reference φ₀ s‖ ≤
      ‖p-q‖+|p.1.1-1|+|p.1.2.2|+|q.1.2.1|+|q.2.1-(φ₀-s)|+‖q.2.2‖ := by
  have hU : |p.1.2.1-q.1.2.1| ≤ ‖p-q‖ :=
    ((norm_fst_le (p-q).1.2).trans (norm_snd_le (p-q).1)).trans (norm_fst_le (p-q))
  have hθ : |p.2.1-q.2.1| ≤ ‖p-q‖ := (norm_fst_le (p-q).2).trans (norm_snd_le (p-q))
  have hξ : ‖p.2.2-q.2.2‖ ≤ ‖p-q‖ := (norm_snd_le (p-q).2).trans (norm_snd_le (p-q))
  have hPu : |p.1.2.1| ≤ ‖p-q‖+|q.1.2.1| := by
    simpa only [sub_add_cancel] using (abs_add_le (p.1.2.1-q.1.2.1) q.1.2.1).trans (add_le_add hU le_rfl)
  have hPθ := (abs_sub_le p.2.1 q.2.1 (φ₀-s)).trans (add_le_add hθ le_rfl)
  have hPξ : ‖p.2.2‖ ≤ ‖p-q‖+‖q.2.2‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (p.2.2-q.2.2) q.2.2).trans (add_le_add hξ le_rfl)
  change max (max ‖p.1.1-1‖ (max ‖p.1.2.1-0‖ ‖p.1.2.2-0‖))
      (max ‖p.2.1-(φ₀-s)‖ ‖p.2.2-0‖) ≤ _
  simp only [sub_zero,Real.norm_eq_abs,max_le_iff]
  have hn := norm_nonneg (p-q)
  have ha := abs_nonneg (p.1.1-1)
  have hv := abs_nonneg p.1.2.2
  have hu := abs_nonneg q.1.2.1
  have hθ₀ := abs_nonneg (q.2.1-(φ₀-s))
  have hx := norm_nonneg q.2.2
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

/-- On the original stopped material interval the only unresolved chart
difference is the genuine triggered-minus-quiet parameter difference. -/
theorem distance_on_histories {q L B δ r C ε η Cphase Cres Cevt Cb T te S : ℝ}
    (hq : 3 ≤ q) (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hr : 0 < r) (hrmax : r ≤ 1/16)
    (hC : 1 ≤ C) (hCphase : 0 ≤ Cphase) (hT : 0 < T) (hT1 : T ≤ 1)
    (degrees : Finset ℕ) (hNumeric : QuietNumericalData q L B ε δ r η (2*C) degrees)
    {N : ℕ} {hq₀ : 1 < q} {eQ : ∀ p : Parameters q L B N,
      LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p : Parameters q L B N} {u : ℝ → VortexState}
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet : QuietData q L B δ r C N eQ p) (he : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e)
    (hLower : LowerMatchingData q L B N p u eQ e) (ψ : ℝ)
    (hBudget : QuietPatchBudgetData q L δ r (2*C) N (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p))
    (hStable : QuietStableData q L (2*C) Cb N (QuietHierarchyInitialCarrier.tag eQ p))
    (hGrowth : QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ p))
    (k : Fin (N+1)) (hk : (k:ℕ) < N) (φ : ℝ → ℝ) (Φ : Fin 2 → ℝ → ℝ)
    (hφ : QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ)
    (hψ : PhaseWitnessData q L δ 0 (T/tau q L k) Cphase Cres k N (eQ p).vorticity
      (QuietHierarchyInitialCarrier.tag eQ p) (Φ 0))
    (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L k*S ≤ T) :
    let τ := tau q L k
    let w := ReferenceBox.width q L k
    let D := SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cphase Cevt
    let K := 2*shapeCost C+|B|+2*D+|Cevt|
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω := (e ψ).vorticity
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let P := fun h s => actualParameters q L (μ h) k (Φ h) (time te τ s)
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t => Z t+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T, axes q L k (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, SourceSupportRadiusContinuity.rawRadius (μ₀ k) F
      (ClusterCorrectedTransport.centers (μ 1 k)) t ≤ d q L k*(r/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4, variance (μ 1 k i t)) ≤ 8*C*(a q L k)^2) →
      ∀ s ∈ Icc (0:ℝ) S, ‖P 1 s-ReferenceChartUpperGradientProjection.reference (φ te) s‖ ≤
        ‖P 1 s-P 0 s‖+K*w*(1+te/τ+s)^2 := by
  dsimp only
  intro hMacro hBox hCore hVar s hs
  let τ := tau q L k
  let w := ReferenceBox.width q L k
  let D := SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cphase Cevt
  let g := τ*h L^beta q
  let v := te/τ+s
  let t := time te τ s
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let P := fun h => actualParameters q L (μ h) k (Φ h) t
  have hτ : 0 < τ := tau_pos q L k
  have hg : 0 ≤ g := mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hgw : g ≤ w := le_add_of_nonneg_right (sq_nonneg _)
  have hw := hg.trans hgw
  have hv : 0 ≤ v := add_nonneg (div_nonneg hte hτ.le) hs.1
  have ht : t ∈ Icc (0:ℝ) T := ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),
    (add_le_add (le_refl te) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT1⟩
  have htAge : t/τ=v := by dsimp only [t,time,v]; field_simp
  have hqBox : axes q L k (μ 0) t ∈ SourceQuietChartClosure.sourceBox :=
    interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 t ht1 k).1
  obtain ⟨hU,hA,hV⟩ := (on_event hq hδ hδmax hr hrmax hC hT hT1 degrees hNumeric hQuiet he hLower
    ψ k hk hte hS hEnd hMacro hBox hCore hVar).2 s hs
  have hA' : |(P 1).1.1-1| ≤ shapeCost C*w*v := by
    change |(actualParameters q L (μ 1) k (Φ 1) t).1.1-1| ≤ _
    rw [parameters_shape _ (hBox t ht)]; exact hA
  have hV' : |(P 1).1.2.2| ≤ shapeCost C*w := by
    change |(actualParameters q L (μ 1) k (Φ 1) t).1.2.2| ≤ _
    rw [parameters_shape _ (hBox t ht)]; exact hV
  have hU' : |(P 0).1.2.1| ≤ |B| *w := by
    change |(actualParameters q L (μ 0) k (Φ 0) t).1.2.1| ≤ _
    rw [parameters_shape _ hqBox]; exact hU
  have hθ : |(P 0).2.1-(φ te-s)| ≤ 2*D*w*(1+v)^2 := by
    change |Φ 0 (time te (tau q L k) s)-(φ te-s)| ≤ 2*D*w*(1+v)^2
    simpa only [v,τ,w,D,←add_assoc] using drift_on_event hq hδ hδmax hr hrmax hC hCphase hT hT1 degrees
      hNumeric hQuiet hBudget hStable hGrowth k φ (Φ 0) hφ hψ hte hS hEnd s hs
  let ρ := positionRatio q L k
  have hρ : 0 ≤ ρ := (positionRatio_pos q L k).le
  have hρ1 : ρ ≤ 1 := (positionRatio_le_one_eighth hq hNumeric.1 k).trans (by norm_num)
  obtain ⟨_,hξ,hB0,hBA,_⟩ := hGrowth k t ht1
  change ‖(P 0).2.2‖ ≤ ρ*(Cevt*ρ^2)*(t/τ) at hξ
  change 0 ≤ Cevt*ρ^2 at hB0
  change Cevt*ρ^2 ≤ Cevt*g at hBA
  rw [htAge] at hξ
  have hξ' : ‖(P 0).2.2‖ ≤ |Cevt| *w*v := by
    apply hξ.trans
    apply mul_le_mul_of_nonneg_right _ hv
    exact ((mul_le_of_le_one_left hB0 hρ1).trans hBA).trans <|
      mul_le_mul (le_abs_self _) hgw hg (abs_nonneg _)
  have hcost : 0 ≤ shapeCost C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : 1 ≤ (1+v)^2 := by nlinarith only [hv,sq_nonneg v]
  have htquad : v ≤ (1+v)^2 := by nlinarith only [hv,sq_nonneg v]
  have hAp := hA'.trans (mul_le_mul_of_nonneg_left htquad (mul_nonneg hcost hw))
  have hVp := hV'.trans (le_mul_of_one_le_right (mul_nonneg hcost hw) hquad)
  have hUp := hU'.trans (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hw) hquad)
  have hξp := hξ'.trans (mul_le_mul_of_nonneg_left htquad (mul_nonneg (abs_nonneg _) hw))
  have h := distance_to_reference (P 1) (P 0) (φ te) s
  apply h.trans
  have hAll := add_le_add (add_le_add (add_le_add (add_le_add hAp hVp) hUp) hθ) hξp
  change _ ≤ ‖P 1-P 0‖+(2*shapeCost C+|B|+2*D+|Cevt|)*w*(1+te/τ+s)^2
  rw [add_assoc (1:ℝ) (te/τ) s]
  change _ ≤ ‖P 1-P 0‖+(2*shapeCost C+|B|+2*D+|Cevt|)*w*(1+v)^2
  linarith only [hAll]

end EulerLean.Patch.QuietReceiverRigidChart
