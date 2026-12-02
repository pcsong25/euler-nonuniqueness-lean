import EulerLean.Patch.OriginalReceiverDelayIntegral

namespace EulerLean.Patch.OriginalReceiverDelayEndpoint
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open ClusterCorrectedTransport CorrectedEnergyStatic HierarchySourceCurrentWeightedDefectC1
open ActualReceiverShapeBounds (state)
open scoped Topology Interval

private theorem exists_lipschitz_Q : ∃ C : ℝ, 1 ≤ C ∧
    ∀ u ∈ Icc (-(1:ℝ)/16) (1/16), ∀ v ∈ Icc (-(1:ℝ)/16) (1/16),
      |SourceSectionDelayPrimitive.Q u-SourceSectionDelayPrimitive.Q v| ≤ C*|u-v| := by
  obtain ⟨C,hC,hD⟩ := SourceSectionDelayPrimitive.exists_bound_D
  refine ⟨C,hC,?_⟩
  intro u hu v hv
  have h0 : (0:ℝ) ∈ Icc (-(1:ℝ)/16) (1/16) := by norm_num
  have he := intervalIntegral.integral_interval_sub_left
    (SourceSectionDelayPrimitive.intervalIntegrable_D h0 hu)
    (SourceSectionDelayPrimitive.intervalIntegrable_D h0 hv)
  change |(∫x in (0:ℝ)..u,SourceSectionDelayPrimitive.D x)-
    (∫x in (0:ℝ)..v,SourceSectionDelayPrimitive.D x)| ≤ C*|u-v|
  rw [he]
  rw [←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  change |SourceSectionDelayPrimitive.D x| ≤ C
  exact hD x (ordConnected_Icc.uIcc_subset hv hu (uIoc_subset_uIcc hx))

theorem at_positive_crossing {q B δ rn C ε η Csched tol:ℝ}
    (hq:3 ≤ q) (hδ:0 < δ) (hδmax:δ ≤ 1/64) (hrn:0 < rn) (hrnmax:rn ≤ 1/16)
    (hC:1 ≤ C) (htol:0 < tol) :  ∀ᶠ L:ℝ in atTop, ∀  {T H:ℝ},0 < T → T ≤ 1 → 
    ∀  degrees:Finset ℕ, QuietNumericalData q L B ε δ rn η (2*C) degrees → 
     ∀  {N:ℕ} {hq0:1 < q}
    {eQ: ∀ p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} {u:ℝ → VortexState}
    {eT: ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet → 
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT → 
    LowerMatchingData q L B N pquiet u eQ eT → 
     ∀ ψ:ℝ, ∀ n:Fin (N+1),(n:ℕ) < N → 
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun(h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    ( ∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) → 
    ( ∀ t ∈ Icc (0:ℝ) T,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) → 
    ( ∀ t ∈ Icc (0:ℝ) T,core t ≤ d*(rn/2)) → 
    ( ∀ t ∈ Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) → 
    ( ∀ t ∈ Icc (0:ℝ) T,|unstable q L n (μ 1) t|  < 1/16) → T/τ ≤ H → H ≤ Csched*(1+Scales.ell q L n) → 
    let p := fun s=>state q L n (μ 1) (time 0 τ s)
    let qQ := fun s=>state q L n (μ 0) (time 0 τ s)
    let U := fun s=>(p s).2.1
    let rate := fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
    ∀ sexit ∈ Icc (0:ℝ) (T/τ), ∀ hStar ∈ Icc (0:ℝ) (1/16),
      U sexit-(qQ sexit).2.1=hStar →
      |(∫s in (0:ℝ)..sexit,rate s-lambda)-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)| ≤ tol := by
  obtain ⟨Cd,hCd,hQlip⟩ := exists_lipschitz_Q
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  filter_upwards [OriginalReceiverDelayIntegral.uniformly_small (B:=B) (ε:=ε) (η:=η)
      (Csched:=Csched) hq hδ hδmax hrn hrnmax hC (half_pos htol),
    ReferenceBox.eventually_all_small hq (by positivity : 0 ≤ 2*Cd*|B|) (half_pos htol)] with L hRate hSmall
  intro T H hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH hSchedule
  let τ := tau q L n
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let p := fun s => state q L n (μ 1) (time 0 τ s)
  let qQ := fun s => state q L n (μ 0) (time 0 τ s)
  let U := fun s => (p s).2.1
  let rate := fun s => SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
  have hτ : 0 < τ := tau_pos q L n
  have hS : 0 ≤ T/τ := div_nonneg hT.le hτ.le
  have hTime (s:ℝ) (hs:s ∈ Icc (0:ℝ) (T/τ)) : time 0 τ s ∈ Icc (0:ℝ) T := by
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1)
    · change 0+τ*s ≤ T
      simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hs.2
  obtain ⟨h0,_,_,_,_,_,hIntegral⟩ := hRate hT hEnd degrees hNumeric hQuiet hTagT hLower ψ n hn
    hMacro hBox hCore hVar hOpen hH hSchedule
  have hAbs := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  have hw : 0 ≤ ReferenceBox.width q L n := add_nonneg
    (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hUs (s:ℝ) (hs:s ∈ Icc (0:ℝ) (T/τ)) : U s ∈ Icc (-(1:ℝ)/16) (1/16) := by
    have hu : |U s| < 1/16 := hOpen _ (hTime s hs)
    have h := abs_lt.mp hu
    constructor <;> linarith only [h.1,h.2]
  have hU0 : |U 0| ≤ |B| *ReferenceBox.width q L n := by
    have h0' : U 0=pquiet.val n := h0
    rw [h0']
    exact (pquiet.property n).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hw)
  have hQ0 : |SourceSectionDelayPrimitive.Q (U 0)| ≤ Cd*(|B| *ReferenceBox.width q L n) := by
    have h := hQlip (U 0) (hUs 0 ⟨le_rfl,hS⟩) 0 (by norm_num)
    rw [SourceSectionDelayPrimitive.Q_zero,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hU0 hCd0)
  intro sexit hs hStar hh hCross
  have hUexit : |U sexit-hStar| ≤ |B| *ReferenceBox.width q L n := by
    have hQuietBound := (hAbs.1.2.2 _ (hTime sexit hs)).2.2.1
    have he : U sexit-hStar=(qQ sexit).2.1 := by linarith only [hCross]
    rw [he]
    exact hQuietBound
  have hQexit := (hQlip (U sexit) (hUs sexit hs) hStar ⟨by linarith only [hh.1],hh.2⟩).trans
    (mul_le_mul_of_nonneg_left hUexit hCd0)
  have hEndpoint : |(SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q (U 0))-
      SourceSectionDelayPrimitive.Q hStar| ≤ 2*Cd*|B| *ReferenceBox.width q L n := by
    have he : (SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q (U 0))-
      SourceSectionDelayPrimitive.Q hStar =
      (SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q hStar)-SourceSectionDelayPrimitive.Q (U 0) := by ring
    rw [he]
    have hTri := abs_sub_le (SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q hStar)
      0 (SourceSectionDelayPrimitive.Q (U 0))
    simp only [sub_zero,zero_sub,abs_neg] at hTri
    exact hTri.trans ((add_le_add hQexit hQ0).trans_eq (by ring))
  rw [←SourceSectionDelayPrimitive.Q_eq_source_integral hh.1 hh.2]
  have h := abs_sub_le (∫s in (0:ℝ)..sexit,rate s-lambda)
    (SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q (U 0)) (SourceSectionDelayPrimitive.Q hStar)
  exact h.trans ((add_le_add (hIntegral 0 ⟨le_rfl,hS⟩ sexit hs) hEndpoint).trans
    (by linarith only [hSmall.2 (n:ℕ)]))

/-- No later clock reset: an arbitrary original entry retains its exact
Q(U(entry)) correction. Smallness of that value is a separate paid datum. -/
theorem at_crossing_from_entry {q B δ rn C ε η Csched tol:ℝ}
    (hq:3 ≤ q) (hδ:0 < δ) (hδmax:δ ≤ 1/64) (hrn:0 < rn) (hrnmax:rn ≤ 1/16)
    (hC:1 ≤ C) (htol:0 < tol) :  ∀ᶠ L:ℝ in atTop, ∀  {T H:ℝ},0 < T → T ≤ 1 → 
    ∀  degrees:Finset ℕ, QuietNumericalData q L B ε δ rn η (2*C) degrees → 
     ∀  {N:ℕ} {hq0:1 < q}
    {eQ: ∀ p:Parameters q L B N,LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {pquiet:Parameters q L B N} {u:ℝ → VortexState}
    {eT: ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B pquiet (u 0) ψ)},
    QuietData q L B δ rn C N eQ pquiet → 
    TriggeredHierarchyEulerParameterFamily.TagData pquiet (u 0) eT → 
    LowerMatchingData q L B N pquiet u eQ eT → 
     ∀ ψ:ℝ, ∀ n:Fin (N+1),(n:ℕ) < N → 
    let τ := Scales.tau q L n
    let d := Scales.d q L n
    let μ := fun(h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
      else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
    let μ0 := TriggeredHierarchyFiniteTagDataC1.initialTag q L B pquiet (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z := TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core := SourceSupportRadiusContinuity.rawRadius (μ0 n) F (centers (μ 1 n))
    ( ∀ t ∈ Icc (0:ℝ) T, ∀ k ≤ N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t ≤ δ*Scales.R L k) → 
    ( ∀ t ∈ Icc (0:ℝ) T,axes q L n (μ 1) t ∈ SourceQuietChartClosure.sourceBox) → 
    ( ∀ t ∈ Icc (0:ℝ) T,core t ≤ d*(rn/2)) → 
    ( ∀ t ∈ Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t)) ≤ 8*C*(Scales.a q L n)^2) → 
    ( ∀ t ∈ Icc (0:ℝ) T,|unstable q L n (μ 1) t|  < 1/16) → T/τ ≤ H → H ≤ Csched*(1+Scales.ell q L n) → 
    let p := fun s=>state q L n (μ 1) (time 0 τ s)
    let qQ := fun s=>state q L n (μ 0) (time 0 τ s)
    let U := fun s=>(p s).2.1
    let rate := fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
    ∀ a ∈ Icc (0:ℝ) (T/τ), ∀ sexit ∈ Icc a (T/τ), ∀ hStar ∈ Icc (0:ℝ) (1/16),
      U sexit-(qQ sexit).2.1=hStar →
      |(∫s in a..sexit,rate s-lambda)-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+SourceSectionDelayPrimitive.Q (U a)| ≤ tol := by
  obtain ⟨Cd,hCd,hQlip⟩ := exists_lipschitz_Q
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  filter_upwards [OriginalReceiverDelayIntegral.uniformly_small (B:=B) (ε:=ε) (η:=η)
      (Csched:=Csched) hq hδ hδmax hrn hrnmax hC (half_pos htol),
    ReferenceBox.eventually_all_small hq (by positivity : 0 ≤ Cd*|B|) (half_pos htol)] with L hRate hSmall
  intro T H hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH hSchedule
  let τ := tau q L n
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let p := fun s => state q L n (μ 1) (time 0 τ s)
  let qQ := fun s => state q L n (μ 0) (time 0 τ s)
  let U := fun s => (p s).2.1
  let rate := fun s => SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
  have hτ : 0 < τ := tau_pos q L n
  have hTime (s:ℝ) (hs:s ∈ Icc (0:ℝ) (T/τ)) : time 0 τ s ∈ Icc (0:ℝ) T := by
    constructor
    · exact add_nonneg le_rfl (mul_nonneg hτ.le hs.1)
    · change 0+τ*s ≤ T
      simpa only [zero_add,mul_comm] using (le_div_iff₀ hτ).mp hs.2
  obtain ⟨_,_,_,_,_,_,hIntegral⟩ := hRate hT hEnd degrees hNumeric hQuiet hTagT hLower ψ n hn
    hMacro hBox hCore hVar hOpen hH hSchedule
  have hAbs := OriginalAbsoluteReceiverShape.on_original_history hq hδ hδmax hrn hrnmax hC hT hEnd
    degrees hNumeric hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar
  intro a ha sexit hs hStar hh hCross
  have hs0 : sexit ∈ Icc (0:ℝ) (T/τ) := ⟨ha.1.trans hs.1,hs.2⟩
  have hUs : U sexit ∈ Icc (-(1:ℝ)/16) (1/16) := by
    have hu : |U sexit| < 1/16 := hOpen _ (hTime sexit hs0)
    have h := abs_lt.mp hu
    constructor <;> linarith only [h.1,h.2]
  have hUexit : |U sexit-hStar| ≤ |B| *ReferenceBox.width q L n := by
    have hQuietBound := (hAbs.1.2.2 _ (hTime sexit hs0)).2.2.1
    have he : U sexit-hStar=(qQ sexit).2.1 := by linarith only [hCross]
    rw [he]
    exact hQuietBound
  have hQexit := (hQlip (U sexit) hUs hStar ⟨by linarith only [hh.1],hh.2⟩).trans
    (mul_le_mul_of_nonneg_left hUexit hCd0)
  rw [←SourceSectionDelayPrimitive.Q_eq_source_integral hh.1 hh.2]
  have he : (∫s in a..sexit,rate s-lambda)-SourceSectionDelayPrimitive.Q hStar+SourceSectionDelayPrimitive.Q (U a)=
      ((∫s in a..sexit,rate s-lambda)-(SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q (U a)))+
      (SourceSectionDelayPrimitive.Q (U sexit)-SourceSectionDelayPrimitive.Q hStar) := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (hIntegral a ha sexit hs) hQexit).trans
    (by linarith only [hSmall.2 (n:ℕ)]))

end EulerLean.Patch.OriginalReceiverDelayEndpoint
