import EulerLean.Patch.OriginalReceiverDelayEndpoint

/-! Exact logarithmic timing with the actual weighted crossing amplitude.
The amplitude is not identified with the forcing coefficient here. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverCorrectedClock
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 QuietHierarchyEulerParameterFamily
open ClusterCorrectedTransport CorrectedEnergyStatic HierarchySourceCurrentWeightedDefectC1
open ActualReceiverShapeBounds (state)
open scoped Topology Interval

private theorem clock_identity {ε hStar lam a s:ℝ} (hε:0<ε) (hh:0<hStar)
    (rate:ℝ→ℝ) (hRate:IntervalIntegrable rate volume a s):
    let amp:=ε⁻¹*hStar*Real.exp (-(∫v in a..s,rate v))
    0<amp ∧ lam*(s-a)+(∫v in a..s,rate v-lam)=
      Real.log (1/ε)+Real.log hStar-Real.log amp:=by
  dsimp only
  have hLog:Real.log (ε⁻¹*hStar*Real.exp (-(∫v in a..s,rate v)))=
      Real.log (1/ε)+Real.log hStar-(∫v in a..s,rate v):=by
    rw [Real.log_mul (mul_ne_zero (inv_ne_zero hε.ne') hh.ne') (Real.exp_ne_zero _),
      Real.log_mul (inv_ne_zero hε.ne') hh.ne',Real.log_inv,Real.log_exp,
      Real.log_div one_ne_zero hε.ne',Real.log_one]
    ring
  refine ⟨mul_pos (mul_pos (inv_pos.mpr hε) hh) (Real.exp_pos _),?_⟩
  rw [intervalIntegral.integral_sub hRate intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [hLog]

private theorem clock_error {ε hStar lam a s delay err:ℝ} (hε:0<ε) (hh:0<hStar)
    (hlam:0<lam) (rate:ℝ→ℝ) (hRate:IntervalIntegrable rate volume a s)
    (hError:|(∫v in a..s,rate v-lam)-delay|≤err):
    let amp:=ε⁻¹*hStar*Real.exp (-(∫v in a..s,rate v))
    0<amp ∧ |s-a-(Real.log (1/ε)+Real.log hStar-Real.log amp-delay)/lam|≤err/lam:=by
  obtain ⟨hAmp,hId⟩:=clock_identity hε hh rate hRate (lam:=lam)
  refine ⟨hAmp,?_⟩
  have he:s-a-(Real.log (1/ε)+Real.log hStar-
      Real.log (ε⁻¹*hStar*Real.exp (-(∫v in a..s,rate v)))-delay)/lam=
      -((∫v in a..s,rate v-lam)-delay)/lam:=by
    apply (eq_div_iff hlam.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hlam.ne']
    linarith only [hId]
  rw [he,abs_div,abs_neg,abs_of_pos hlam]
  exact div_le_div_of_nonneg_right hError hlam.le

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
    ∀ sexit ∈ Icc (0:ℝ) (T/τ), ∀ hStar ∈ Icc (0:ℝ) (1/16),0<hStar →
      U sexit-(qQ sexit).2.1=hStar →
      let amp:=(Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in (0:ℝ)..sexit,rate s))
      IntervalIntegrable rate volume 0 sexit ∧ 0<amp ∧
      amp=(Scales.epsilon q L n)⁻¹*Real.exp (-(∫s in (0:ℝ)..sexit,rate s))*
        (U sexit-(qQ sexit).2.1) ∧
      |sexit-(Scales.ell q L n+Real.log hStar-Real.log amp-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda|≤tol := by
  obtain ⟨Ct,hCt,hOriginal⟩:=OriginalReceiverDelayIntegral.exists_constant
  filter_upwards [OriginalReceiverDelayEndpoint.at_positive_crossing (B:=B) (ε:=ε) (η:=η)
    (Csched:=Csched) hq hδ hδmax hrn hrnmax hC (mul_pos htol lambda_pos)] with L hDelay
  intro T H hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH hSchedule
  let τ:=Scales.tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let p:=fun s=>state q L n (μ 1) (time 0 τ s)
  let qQ:=fun s=>state q L n (μ 0) (time 0 τ s)
  let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
  have hActual:=hOriginal hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar hOpen hH
  have hRate:IntervalIntegrable rate volume 0 (T/τ):=hActual.2.2.2.2.1
  have hS:0≤T/τ:=(div_pos hT (Scales.tau_pos q L n)).le
  have hε:0<Scales.epsilon q L n:=Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hNumeric.1) q n
  intro sexit hs hStar hh hPos hCross
  have hIE:IntervalIntegrable rate volume 0 sexit:=hRate.mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le hS]
    exact Icc_subset_Icc le_rfl hs.2)
  have hError:=hDelay hT hEnd degrees hNumeric hQuiet hTagT hLower ψ n hn
    hMacro hBox hCore hVar hOpen hH hSchedule sexit hs hStar hh hCross
  obtain ⟨hAmp,hClock⟩:=clock_error hε hPos lambda_pos rate hIE hError
  refine ⟨hIE,hAmp,?_,?_⟩
  · rw [hCross]
    ring
  · change |sexit-(Real.log (1/Scales.epsilon q L n)+Real.log hStar-
        Real.log ((Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in (0:ℝ)..sexit,rate s)))-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v))/lambda|≤tol
    simpa only [sub_zero,mul_div_cancel_right₀ _ lambda_pos.ne'] using hClock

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
    ∀ sexit ∈ Icc (0:ℝ) (T/τ), ∀ hStar ∈ Icc (0:ℝ) (1/16),0<hStar →
      U sexit-(qQ sexit).2.1=hStar →
      ∀a∈Icc (0:ℝ) sexit,
      let amp:=(Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in a..sexit,rate s))
      IntervalIntegrable rate volume a sexit ∧ 0<amp ∧
      amp=(Scales.epsilon q L n)⁻¹*Real.exp (-(∫s in a..sexit,rate s))*
        (U sexit-(qQ sexit).2.1) ∧
      |sexit-a-(Scales.ell q L n+Real.log hStar-Real.log amp-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
          SourceSectionDelayPrimitive.Q (U a))/lambda|≤tol := by
  obtain ⟨Ct,hCt,hOriginal⟩:=OriginalReceiverDelayIntegral.exists_constant
  filter_upwards [OriginalReceiverDelayEndpoint.at_crossing_from_entry (B:=B) (ε:=ε) (η:=η)
    (Csched:=Csched) hq hδ hδmax hrn hrnmax hC (mul_pos htol lambda_pos)] with L hDelay
  intro T H hT hEnd degrees hNumeric N hq0 eQ pquiet u eT hQuiet hTagT hLower ψ n hn
  dsimp only
  intro hMacro hBox hCore hVar hOpen hH hSchedule
  let τ:=Scales.tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ pquiet
    else TriggeredHierarchyFiniteTagDataC1.tag pquiet (u 0) eT ψ
  let p:=fun s=>state q L n (μ 1) (time 0 τ s)
  let qQ:=fun s=>state q L n (μ 0) (time 0 τ s)
  let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (p s) (qQ s)
  have hActual:=hOriginal hq hδ hδmax hrn hrnmax hC hT hEnd degrees hNumeric
    hQuiet hTagT hLower ψ n hn hMacro hBox hCore hVar hOpen hH
  have hRate:IntervalIntegrable rate volume 0 (T/τ):=hActual.2.2.2.2.1
  have hS:0≤T/τ:=(div_pos hT (Scales.tau_pos q L n)).le
  have hε:0<Scales.epsilon q L n:=Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hNumeric.1) q n
  intro sexit hs hStar hh hPos hCross a ha
  have hIE:IntervalIntegrable rate volume a sexit:=hRate.mono_set (by
    rw [uIcc_of_le ha.2,uIcc_of_le hS]
    exact Icc_subset_Icc ha.1 hs.2)
  have hError:=hDelay hT hEnd degrees hNumeric hQuiet hTagT hLower ψ n hn
    hMacro hBox hCore hVar hOpen hH hSchedule a ⟨ha.1,ha.2.trans hs.2⟩ sexit ⟨ha.2,hs.2⟩ hStar hh hCross
  have hErr:|(∫s in a..sexit,rate s-lambda)-
      ((∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)-
        SourceSectionDelayPrimitive.Q ((p a).2.1))|≤tol*lambda:=by
    change |(∫s in a..sexit,rate s-lambda)-
      (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
        SourceSectionDelayPrimitive.Q ((p a).2.1)|≤tol*lambda at hError
    have he:(∫s in a..sexit,rate s-lambda)-
      ((∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)-SourceSectionDelayPrimitive.Q ((p a).2.1))=
      (∫s in a..sexit,rate s-lambda)-(∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
        SourceSectionDelayPrimitive.Q ((p a).2.1):=by ring
    rw [he]
    exact hError
  obtain ⟨hAmp,hClock⟩:=clock_error hε hPos lambda_pos rate hIE hErr
  refine ⟨hIE,hAmp,?_,?_⟩
  · rw [hCross]
    ring
  · change |sexit-a-(Real.log (1/Scales.epsilon q L n)+Real.log hStar-
        Real.log ((Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in a..sexit,rate s)))-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+
          SourceSectionDelayPrimitive.Q ((p a).2.1))/lambda|≤tol
    have he:Real.log (1/Scales.epsilon q L n)+Real.log hStar-
        Real.log ((Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in a..sexit,rate s)))-
        ((∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)-SourceSectionDelayPrimitive.Q ((p a).2.1))=
      Real.log (1/Scales.epsilon q L n)+Real.log hStar-
        Real.log ((Scales.epsilon q L n)⁻¹*hStar*Real.exp (-(∫s in a..sexit,rate s)))-
        (∫v in (0:ℝ)..hStar,SourceSectionDelayPrimitive.sourceD v)+SourceSectionDelayPrimitive.Q ((p a).2.1):=by ring
    rw [he,mul_div_cancel_right₀ tol lambda_pos.ne'] at hClock
    exact hClock

end EulerLean.Patch.OriginalReceiverCorrectedClock
