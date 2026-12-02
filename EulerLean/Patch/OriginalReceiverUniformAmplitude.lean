import EulerLean.Patch.ReceiverWeightReplacement
import EulerLean.Patch.MaterialReceiverGrowth
import EulerLean.Patch.SelectedMaterialSignedGrowth
import EulerLean.Patch.OriginalReceiverStoppedCharts
import EulerLean.Patch.StoppedReceiverEffectiveRate


/-! Finite signed coefficient and weighted crossing amplitude.
No physical stage or crossing is constructed by these analytic lemmas. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverCrossingAmplitude
open Set Filter MeasureTheory Euler Vortex ReceiverCoefficient SignedCoefficient
open CurrentWeightedDifferenceIntegral
open scoped Topology

private theorem exponential_model {K a₀ C₀ r S ψ:ℝ} (u:ℝ→VortexState)
    (ha₀:a₀<0) (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hr:0<r) (hS:0≤S):
    IntervalIntegrable (fun s=>Real.exp (-lambda*s)*actualForcing u r ψ s) volume 0 S ∧
    |(∫s in 0..S,Real.exp (-lambda*s)*actualForcing u r ψ s)-H ψ|≤
      C₀*r+C₀*(1+S+r)*Real.exp (-lambda*S):=by
  have hrr:r^2/r=r:=by field_simp
  have hData:=hSource.2.2.2.2.2.2.2.1 r r hr hr ψ
  simp only [hrr] at hData
  have hF:ContinuousOn (actualForcing u r ψ) (Icc (0:ℝ) S):=
    (continuousOn_actualForcing ha₀ hr (fun t ht=>(hSource.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hI:IntervalIntegrable (fun s=>Real.exp (-lambda*s)*actualForcing u r ψ s) volume 0 S:=
    ((show Continuous (fun s:ℝ=>Real.exp (-lambda*s)) by fun_prop).continuousOn.mul hF).intervalIntegrable_of_Icc hS
  refine ⟨hI,?_⟩
  rw [←intervalIntegral.integral_Ioi_sub_Ioi hData.2.2.1 hS]
  have he:(∫s in Ioi (0:ℝ),Real.exp (-lambda*s)*actualForcing u r ψ s)-
      (∫s in Ioi S,Real.exp (-lambda*s)*actualForcing u r ψ s)-H ψ=
      ((∫s in Ioi (0:ℝ),Real.exp (-lambda*s)*actualForcing u r ψ s)-H ψ)-
        (∫s in Ioi S,Real.exp (-lambda*s)*actualForcing u r ψ s):=by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hData.2.2.2.1 (hData.2.2.2.2.1 S hS).2)

private theorem weighted_model {K a₀ C₀ r b S E ψ:ℝ} (u:ℝ→VortexState)
    (ha₀:a₀<0) (hC₀:0≤C₀)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hr:0<r) (hr1:r≤1) (hb:0≤b) (hS:0≤S) (hE:0≤E) (hE1:E≤1)
    (rate:ℝ→ℝ) (hRate:IntegrableOn rate (Icc (0:ℝ) S))
    (hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤rate s)
    (hEarly:∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤E):
    let l:=lambda/2
    IntervalIntegrable (fun s=>weight rate s*actualForcing u r ψ s) volume 0 S ∧
    |(∫s in 0..S,weight rate s*actualForcing u r ψ s)-H ψ|≤
      2*C₀*(1/l+1/l^2)*(E+Real.exp (-l*b)*(1+b))+
        C₀*r+C₀*(1+S+r)*Real.exp (-lambda*S):=by
  dsimp only
  let f:=actualForcing u r ψ
  have hF:ContinuousOn f (Icc (0:ℝ) S):=
    (continuousOn_actualForcing ha₀ hr (fun t ht=>(hSource.1 t ht).2) ψ).mono Icc_subset_Ici_self
  have hGrowth (s:ℝ)(hs:s∈Icc (0:ℝ) S):|f s|≤C₀*(1+s):=by
    have hData:=hSource.2.2.2.2.2.2.2.1 r r hr hr ψ
    have hrr:r^2/r=r:=by field_simp
    simp only [hrr] at hData
    exact (hData.2.2.2.2.2 s hs.1).2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hr1]) hC₀)
  obtain ⟨hErrI,hErr⟩:=ReceiverWeightReplacement.compare lambda_pos hb hS hE hE1 hC₀
    rate f hRate hLower hF hGrowth hEarly
  obtain ⟨_,_,hWeights⟩:=FullAgeQuadraticWeightedCostHelper.bounds lambda_pos
  have hW:ContinuousOn (weight rate) (Icc (0:ℝ) S):=
    (hWeights (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one rate hRate hLower).1
  have hI:IntervalIntegrable (fun s=>weight rate s*f s) volume 0 S:=
    (hW.mul hF).intervalIntegrable_of_Icc hS
  obtain ⟨hModelI,hModel⟩:=exponential_model u ha₀ hSource hr hS (ψ:=ψ)
  have hCompare:|(∫s in 0..S,weight rate s*f s)-
      (∫s in 0..S,Real.exp (-lambda*s)*f s)|≤
      2*C₀*(1/(lambda/2)+1/(lambda/2)^2)*(E+Real.exp (-(lambda/2)*b)*(1+b)):=by
    rw [←intervalIntegral.integral_sub hI hModelI]
    have he:=intervalIntegral.abs_integral_le_integral_abs
      (f:=fun s=>(weight rate s-Real.exp (-lambda*s))*f s) (μ:=volume) hS
    simpa only [sub_mul] using he.trans hErr
  refine ⟨hI,?_⟩
  exact ((abs_sub_le (∫s in 0..S,weight rate s*f s)
    (∫s in 0..S,Real.exp (-lambda*s)*f s) (H ψ)).trans
      (add_le_add hCompare hModel)).trans_eq (by ring)

/-- Finite actual scalar dynamics retain the inherited value, the absolute
projection error and the signed residual as three separate prices. -/
private theorem amplitude_model {K a₀ C₀ r b S E ψ ε I P J:ℝ} (u:ℝ→VortexState)
    (ha₀:a₀<0) (hC₀:0≤C₀)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hr:0<r) (hr1:r≤1) (hb:0≤b) (hS:0≤S) (hE:0≤E) (hE1:E≤1) (hε:0<ε)
    (rate Δ g R:ℝ→ℝ) (hAC:AbsolutelyContinuousOnInterval Δ 0 S)
    (hRate:IntegrableOn rate (Icc (0:ℝ) S))
    (hg:IntegrableOn g (Icc (0:ℝ) S)) (hR:IntegrableOn R (Icc (0:ℝ) S))
    (hD:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),HasDerivAt Δ (rate s*Δ s+ε*g s+R s) s)
    (hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤rate s)
    (hEarly:∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤E)
    (hInit:|Δ 0|≤I*ε)
    (hProjection:(∫s in 0..S,weight rate s*|g s-actualForcing u r ψ s|)≤P)
    (hError:(∫s in 0..S,weight rate s*|R s|)/ε≤J):
    let l:=lambda/2
    IntervalIntegrable (fun s=>weight rate s*g s) volume 0 S ∧
    IntervalIntegrable (fun s=>weight rate s*R s) volume 0 S ∧
    ε⁻¹*weight rate S*Δ S=ε⁻¹*Δ 0+(∫s in 0..S,weight rate s*g s)+ε⁻¹*(∫s in 0..S,weight rate s*R s) ∧
    |ε⁻¹*weight rate S*Δ S-H ψ|≤I+P+J+
      2*C₀*(1/l+1/l^2)*(E+Real.exp (-l*b)*(1+b))+
        C₀*r+C₀*(1+S+r)*Real.exp (-lambda*S):=by
  dsimp only
  have hForce:IntegrableOn (fun s=>ε*g s+R s) (Icc (0:ℝ) S):=(hg.const_mul ε).add hR
  obtain ⟨hw,_,hVOC⟩:=StoppedWeightedReceiverCrossing.weighted_identity hS hAC hRate hForce
    (hD.mono fun s hs=>by simpa only [add_assoc] using hs)
  have hgi:IntervalIntegrable (fun s=>weight rate s*g s) volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (hg.continuousOn_mul hw isCompact_Icc)
  have hri:IntervalIntegrable (fun s=>weight rate s*R s) volume 0 S:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr (hR.continuousOn_mul hw isCompact_Icc)
  obtain ⟨hfi,hModel⟩:=weighted_model u ha₀ hC₀ hSource hr hr1 hb hS hE hE1 rate hRate hLower hEarly (ψ:=ψ)
  have hProjection':|(∫s in 0..S,weight rate s*g s)-
      (∫s in 0..S,weight rate s*actualForcing u r ψ s)|≤P:=by
    rw [←intervalIntegral.integral_sub hgi hfi]
    have hh:=intervalIntegral.abs_integral_le_integral_abs
      (f:=fun s=>weight rate s*(g s-actualForcing u r ψ s)) (μ:=volume) hS
    have hwabs (s:ℝ):|weight rate s|=weight rate s:=abs_of_pos (Real.exp_pos _)
    simp only [abs_mul,hwabs] at hh
    simpa only [mul_sub] using hh.trans hProjection
  have hValue:=((abs_sub_le (∫s in 0..S,weight rate s*g s)
    (∫s in 0..S,weight rate s*actualForcing u r ψ s) (H ψ)).trans
      (add_le_add hProjection' hModel))
  have hEq:=hVOC S ⟨hS,le_rfl⟩
  simp_rw [mul_add,show ∀s,weight rate s*(ε*g s)=ε*(weight rate s*g s) by intro s;ring] at hEq
  rw [intervalIntegral.integral_add (hgi.const_mul ε) hri,intervalIntegral.integral_const_mul] at hEq
  have hScaled:ε⁻¹*weight rate S*Δ S=ε⁻¹*Δ 0+
      (∫s in 0..S,weight rate s*g s)+ε⁻¹*(∫s in 0..S,weight rate s*R s):=by
    calc
      _=ε⁻¹*(weight rate S*Δ S):=by ring
      _=ε⁻¹*(Δ 0+(ε*(∫s in 0..S,weight rate s*g s)+(∫s in 0..S,weight rate s*R s))):=by rw [hEq]
      _=_:=by field_simp;ring
  have hI:|ε⁻¹*Δ 0|≤I:=by
    have hi:|Δ 0|/ε≤I:=(div_le_iff₀ hε).mpr hInit
    simpa only [abs_mul,abs_of_pos (inv_pos.mpr hε),div_eq_mul_inv,mul_comm] using hi
  have hJ:|ε⁻¹*(∫s in 0..S,weight rate s*R s)|≤J:=by
    have hh:=intervalIntegral.abs_integral_le_integral_abs
      (f:=fun s=>weight rate s*R s) (μ:=volume) hS
    have hwabs (s:ℝ):|weight rate s|=weight rate s:=abs_of_pos (Real.exp_pos _)
    simp only [abs_mul,hwabs] at hh
    have hdiv:|(∫s in 0..S,weight rate s*R s)|/ε≤J:=
      (div_le_div_of_nonneg_right hh hε.le).trans hError
    simpa only [abs_mul,abs_of_pos (inv_pos.mpr hε),div_eq_mul_inv,mul_comm] using hdiv
  refine ⟨hgi,hri,hScaled,?_⟩
  have he:ε⁻¹*weight rate S*Δ S-H ψ=(ε⁻¹*Δ 0+
      ((∫s in 0..S,weight rate s*g s)-H ψ))+ε⁻¹*(∫s in 0..S,weight rate s*R s):=by rw [hScaled];ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hI hValue)) hJ)).trans_eq (by ring)

/-- The genuine material-prefix OUTPUT identifies every function in the
amplitude estimate. The actual inherited value and early-rate price remain
visible; neither is replaced by a fixed sign margin. -/
private theorem on_material_prefix {q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar K a₀ C₀ b E:ℝ}
    {N k:ℕ} (u:ℝ→VortexState) (ha₀:a₀<0) (hC₀:0≤C₀)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hL:0<L) (hr:Scales.timeRatio q L k≤1) (hb:0≤b) (hS:0≤S) (hE:0≤E) (hE1:E≤1)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (φQ:ℝ→ℝ) (Φ:Fin (k+1)→Fin 2→ℝ→ℝ)
    (G:Fin k→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ)
    (hPrefix:SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N k Ω μ u φQ Φ G):
    let rate:=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
    let Δ:=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
    let ψ:=MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ
    let EU:=(ReceiverMaterialSupremum.errors (Scales.epsilon q L k)
      (ReceiverMaterialSupremum.components q L (1/4) Λ te S k μ Φ G rate)).1
    (∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤E)→
    0<hStar→Δ S=hStar→
    let amp:=(Scales.epsilon q L k)⁻¹*hStar*weight rate S
    0<amp ∧
    |amp-H ψ|≤|Δ 0|/Scales.epsilon q L k+(Cz*ζ+tol*(1+EU))+
      2*C₀*(1/(lambda/2)+1/(lambda/2)^2)*(E+Real.exp (-(lambda/2)*b)*(1+b))+
        C₀*Scales.timeRatio q L k+
          C₀*(1+S+Scales.timeRatio q L k)*Real.exp (-lambda*S):=by
  dsimp only
  intro hEarly hh hCross
  let rate:=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let Δ:=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
  let ψ:=MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ
  let f:=actualForcing u (Scales.timeRatio q L k) ψ
  let R:=fun s=>MaterialReceiverExpandingEquation.comparison q L te k Ω μ (Φ (Fin.last k)) s+
    ActualReceiverInnerForcing.inner q L te N k μ (Φ (Fin.last k)) u θ φQ s
  let EU:=(ReceiverMaterialSupremum.errors (Scales.epsilon q L k)
    (ReceiverMaterialSupremum.components q L (1/4) Λ te S k μ Φ G rate)).1
  have hε:=Scales.epsilon_pos hL q k
  have hInit:|Δ 0|≤(|Δ 0|/Scales.epsilon q L k)*Scales.epsilon q L k:=by rw [div_mul_cancel₀ _ hε.ne']
  have hProjection:(∫s in 0..S,weight rate s*|f s-actualForcing u (Scales.timeRatio q L k) ψ s|)≤0:=by
    simp only [f,sub_self,abs_zero,mul_zero,intervalIntegral.integral_zero,le_refl]
  have hLower:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤rate s:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hPrefix.2.2.2.1 s (Ioo_subset_Icc_self hs)).1)
  have hError:(∫s in 0..S,weight rate s*|R s|)/Scales.epsilon q L k≤Cz*ζ+tol*(1+EU):=
    hPrefix.2.2.2.2.2.2.2.2.1 S ⟨hS,le_rfl⟩
  obtain ⟨_,_,_,hBound⟩:=amplitude_model u ha₀ hC₀ hSource (Scales.timeRatio_pos q L k) hr hb hS hE hE1 hε
    rate Δ f R hPrefix.1 hPrefix.2.2.1 hPrefix.2.2.2.2.1 hPrefix.2.2.2.2.2.1 hPrefix.2.2.2.2.2.2.1
      hLower hEarly hInit hProjection hError
  refine ⟨mul_pos (mul_pos (inv_pos.mpr hε) hh) (Real.exp_pos _),?_⟩
  change Δ S=hStar at hCross
  rw [hCross] at hBound
  simpa only [add_zero,mul_assoc,mul_comm] using hBound

/-- Every genuine material crossing eventually lies beyond ANY fixed
native time. This uses the proved absolute amplitude and upper effective
rate, rather than assuming a late endpoint. -/
private theorem crossing_after {q A Mr hStar:ℝ} (hq:3≤q) (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar)
    (b:ℝ):∀ᶠL:ℝ in atTop,∀ {Λ te S θ ζ tol Cz ent Cstar:ℝ} {N k:ℕ},0≤S→
    ∀(Ω:Fin 2→ℝ→Plane→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (u:ℝ→VortexState)(φQ:ℝ→ℝ)(Φ:Fin (k+1)→Fin 2→ℝ→ℝ)
    (G:Fin k→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N k Ω μ u φQ Φ G→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cstar))→
    MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k)) S=hStar→b<S:=by
  filter_upwards [MaterialReceiverGrowth.early_face (ent:=b) hq hA hMr hh] with L hEarly
  intro Λ te S θ ζ tol Cz ent Cstar N k hS Ω μ u φQ Φ G hPrefix hζ hTol hCross
  let rate:=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let Δ:=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
  obtain ⟨_,hUpper,_,_⟩:=hPrefix.2.2.2.2.2.2.2.2.2.2.2 hζ hTol
  by_contra! hSb
  have hs:=hEarly k S hS rate Δ hPrefix.2.2.1
    (fun s hs=>(hPrefix.2.2.2.1 s hs).2) hUpper S ⟨hS,le_min hSb le_rfl⟩
  change Δ S=hStar at hCross
  rw [hCross,abs_of_pos hh] at hs
  exact (lt_irrefl hStar) hs

end EulerLean.Patch.OriginalReceiverCrossingAmplitude

/-! Actual early effective-rate primitive on original stopped histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverEarlyRate
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)
open CurrentWeightedDifferenceIntegral
open scoped Topology

private theorem exists_constants : ∃ Cr≥(1:ℝ),∃ M>0,
    ∀ {q B δ rn C ε η : ℝ}, 3 ≤ q → 0 < δ → δ ≤ 1/64 →
    0 < rn → rn ≤ 1/16 → 1 ≤ C →
    ∀ᶠL:ℝ in atTop,∀ {T:ℝ},0<T→T≤1→
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀ {N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→
    let τ:=tau q L n
    let w:=ReferenceBox.width q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=(eT ψ).vorticity
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z:=TransportedCanonicalReference.reference 1 Ω
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (centers (μ 1 n)) t≤d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(a q L n)^2)→
    ∀te S b Uboot:ℝ,0≤te→0≤S→te+τ*S≤T→te/τ≤1→0≤b→0≤Uboot→
    let pₑ:=fun h s=>ActualReceiverShapeBounds.state q L n (μ h) (time te τ s)
    let rate:=fun s=>SourceSaddleRateDifference.effectiveRate (pₑ 1 s) (pₑ 0 s)
    (∀s∈Icc (0:ℝ) (min b S),weight rate s*|(pₑ 1 s).2.1-(pₑ 0 s).2.1|≤Uboot*epsilon q L n)→
    ContinuousOn rate (Icc (0:ℝ) S)∧IntegrableOn rate (Icc (0:ℝ) S)∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤rate s∧rate s≤M)∧
    ∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤
      Cr*(2*OriginalReceiverStoppedCharts.shapeCost C+2*|B|+Uboot)*(1+b)^2*
        Real.exp (M*b)*(epsilon q L n+w):=by
  obtain ⟨Cr,hCr,M,hM,hBox⟩:=StoppedReceiverEffectiveRate.on_box
  have hCr0:0≤Cr:=zero_le_one.trans hCr
  refine ⟨Cr,hCr,M,hM,?_⟩
  intro q B δ rn C ε η hq hδ hδmax hrn hrnmax hC
  filter_upwards [ReferenceBox.eventually_all_small hq (mul_nonneg hCr0 (abs_nonneg B))
    (by norm_num : (0:ℝ)<1/16)] with L hSmall
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar te S b Uboot hte hS hEnd hAge hb hBoot hUpper
  let τ:=tau q L n
  let w:=ReferenceBox.width q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let pₑ:=fun h s=>ActualReceiverShapeBounds.state q L n (μ h) (time te τ s)
  have ⟨hCharts,hAbs⟩:=OriginalReceiverStoppedCharts.on_event hq hδ hδmax hrn hrnmax hC hT hT1
    degrees hNumeric hQuiet hTag hLower ψ n hn hte hS hEnd hMacro hChart hCore hVar
  have hw:0≤w:=add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hε:0<epsilon q L n:=epsilon_pos (L_pos_of_log_eight_le hNumeric.1) q n
  have hA:0≤OriginalReceiverStoppedCharts.shapeCost C:=by
    unfold OriginalReceiverStoppedCharts.shapeCost
    positivity
  have hQuietSmall:Cr*(|B| *w)≤1/16:=by
    rw [←mul_assoc]
    exact (hSmall.2 n).le
  exact StoppedReceiverEffectiveRate.early hCr0 hM hBox hS hb
    ⟨div_nonneg hte (tau_pos q L n).le,hAge⟩ hw hε.le hA (abs_nonneg B) hBoot
    (pₑ 1) (pₑ 0) (hCharts 1).1 (hCharts 0).1 (hCharts 1).2 (hCharts 0).2
    (fun s hs=>(hAbs s hs).1) hQuietSmall
    (fun s hs=>(hAbs s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩).2) hUpper

/-- Any fixed finite early price is paid uniformly at one scale before
all receiver indices. No logarithmic-cutoff constant is retuned by index. -/
private theorem fixed_price_small {q P tol:ℝ} (hq:3≤q) (hP:0≤P) (htol:0<tol):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,P*(epsilon q L n+ReferenceBox.width q L n)≤tol:=by
  filter_upwards [EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one
    (by norm_num) hP htol 0 0,eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro n
  have hBound:=(hPay n).2.1.trans (hPay n).2.2
  simp only [pow_zero,zero_mul,Real.exp_zero,mul_one] at hBound
  have hD:0≤(D q L n)⁻¹:=inv_nonneg.mpr (D_pos (L_pos_of_log_eight_le hL) q n).le
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) hP).trans hBound

private theorem fixed_early_price_small {q Cr M B C Uboot b tol:ℝ}
    (hq:3≤q) (hCr:0≤Cr) (hUboot:0≤Uboot) (htol:0<tol):
    ∀ᶠL:ℝ in atTop,∀n:ℕ,
    Cr*(2*OriginalReceiverStoppedCharts.shapeCost C+2*|B|+Uboot)*(1+b)^2*Real.exp (M*b)*
      (epsilon q L n+ReferenceBox.width q L n)≤tol:=by
  apply fixed_price_small hq _ htol
  unfold OriginalReceiverStoppedCharts.shapeCost
  positivity

end EulerLean.Patch.OriginalReceiverEarlyRate

namespace EulerLean.Patch.OriginalReceiverUniformAmplitude
open Set Filter MeasureTheory Euler Vortex Scales ReceiverCoefficient SignedCoefficient
open CurrentWeightedDifferenceIntegral
open scoped Topology

private theorem analytic_prices_small {C₀ tol:ℝ} (hC₀:0≤C₀) (htol:0<tol):
    ∃ b ≥ (0:ℝ), ∃ E > 0, E ≤ 1 ∧ ∃ r₀ > 0, r₀ ≤ 1 ∧ ∃ S₀ ≥ (0:ℝ), ∀ {r S:ℝ}, 0 < r → r ≤ r₀ → S₀ ≤ S →
      2*C₀*(1/(lambda/2)+1/(lambda/2)^2)*(E+Real.exp (-(lambda/2)*b)*(1+b))+
        C₀*r+C₀*(1+S+r)*Real.exp (-lambda*S)≤tol:=by
  let l:=lambda/2
  let K:=2*C₀*(1/l+1/l^2)
  have hl:0<l:=half_pos lambda_pos
  have hK:0≤K:=by dsimp only [K]; positivity
  let E:=min 1 (tol/(4*(K+1)))
  let r₀:=min 1 (tol/(4*(C₀+1)))
  have hE:0<E:=lt_min zero_lt_one (div_pos htol (by positivity))
  have hr₀:0<r₀:=lt_min zero_lt_one (div_pos htol (by positivity))
  have hEarly:K*E≤tol/4:=by
    have he: E*(4*(K+1))≤tol:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [he,hE]
  have hRatio:C₀*r₀≤tol/4:=by
    have hr: r₀*(4*(C₀+1))≤tol:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [hr,hr₀]
  have hDecay (a:ℝ) (ha:0<a):Tendsto (fun s:ℝ=>Real.exp (-a*s)*(1+s)) atTop (𝓝 0):=by
    have h0:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
    have h1:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    simp only [Real.rpow_zero,Real.rpow_one,one_mul] at h0 h1
    simpa only [zero_add] using (h0.add h1).congr (fun s=>by ring)
  have hTailLimit:Tendsto (fun b:ℝ=>K*(Real.exp (-l*b)*(1+b))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (hDecay l hl).const_mul K
  obtain ⟨b₀,hTail⟩:=eventually_atTop.mp (hTailLimit.eventually (gt_mem_nhds (show 0<tol/4 by positivity)))
  have hDecayFull:Tendsto (fun s:ℝ=>C₀*(2+ s)*Real.exp (-lambda*s)) atTop (𝓝 0):=by
    have h0:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 lambda lambda_pos
    have h1:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lambda lambda_pos
    simp only [Real.rpow_zero,Real.rpow_one,one_mul] at h0 h1
    simpa only [mul_zero,zero_add] using
      (((h0.const_mul 2).add h1).const_mul C₀).congr (fun s=>by ring)
  obtain ⟨S₁,hFull⟩:=eventually_atTop.mp (hDecayFull.eventually (gt_mem_nhds (show 0<tol/4 by positivity)))
  refine ⟨max 0 b₀,le_max_left _ _,E,hE,min_le_left _ _,r₀,hr₀,min_le_left _ _,max 0 S₁,le_max_left _ _,?_⟩
  intro r S hr hrr hSS
  have hTailSmall:K*(Real.exp (-l*(max 0 b₀))*(1+max 0 b₀))≤tol/4:=(hTail _ (le_max_right _ _)).le
  have hFullSmall:C₀*(2+S)*Real.exp (-lambda*S)≤tol/4:=(hFull _ ((le_max_right _ _).trans hSS)).le
  have hr1:r≤1:=hrr.trans (min_le_left _ _)
  have hrSmall:C₀*r≤tol/4:=(mul_le_mul_of_nonneg_left hrr hC₀).trans hRatio
  have hFin:C₀*(1+S+r)*Real.exp (-lambda*S)≤tol/4:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hr1]:1+S+r≤2+S) hC₀) (Real.exp_pos _).le).trans hFullSmall
  change K*(E+Real.exp (-l*(max 0 b₀))*(1+max 0 b₀))+C₀*r+C₀*(1+S+r)*Real.exp (-lambda*S)≤tol
  linarith only [hEarly,hTailSmall,hrSmall,hFin]

/-- One scale pays the finite model prices at EVERY genuine crossing;
the inherited entry and full signed residual remain separate. -/
private theorem uniform_on_material_prefix {q A Mr hStar C₀ err:ℝ}
    (hq:3≤q) (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err):
    ∃ b ≥ (0:ℝ), ∃ E > 0, E ≤ 1 ∧ ∀ᶠ L:ℝ in atTop,
    ∀ {Λ te S θ ζ tol Cz ent Cstar K a₀:ℝ} {N k:ℕ},0≤S→
    ∀(u:ℝ→VortexState),a₀<0→
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    ∀(Ω:Fin 2→ℝ→Plane→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (φQ:ℝ→ℝ)(Φ:Fin (k+1)→Fin 2→ℝ→ℝ)
    (G:Fin k→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N k Ω μ u φQ Φ G→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cstar))→
    let rate:=OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
    let Δ:=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last k))
    let ψ:=MaterialReceiverSectionPhase.relative (μ 1) k te θ φQ
    let EU:=(ReceiverMaterialSupremum.errors (epsilon q L k)
      (ReceiverMaterialSupremum.components q L (1/4) Λ te S k μ Φ G rate)).1
    (∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤E)→Δ S=hStar→
    let amp:=(epsilon q L k)⁻¹*hStar*weight rate S
    0<amp ∧ |amp-H ψ|≤|Δ 0|/epsilon q L k+Cz*ζ+tol*(1+EU)+err:=by
  obtain ⟨b,hb,E,hE,hE1,r₀,hr₀,hr₀1,S₀,hS₀,hPrices⟩:=analytic_prices_small hC₀ hErr
  have hRatio:Tendsto (fun L:ℝ=>Real.exp (-(alpha q)*L)) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (alpha q) (alpha_pos hq)
  refine ⟨b,hb,E,hE,hE1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hRatio.eventually (gt_mem_nhds hr₀),
    OriginalReceiverCrossingAmplitude.crossing_after hq hA hMr hh S₀] with L hL hRatioL hLate
  intro Λ te S θ ζ tol Cz ent Cstar K a₀ N k hS u ha₀ hSource Ω μ φQ Φ G hPrefix hζ hTol
  dsimp only
  intro hEarly hCross
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hr:timeRatio q L k≤r₀:=by
    apply le_trans _ hRatioL.le
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (mul_nonneg hL0.le (alpha_pos hq).le) (Nat.cast_nonneg (α:=ℝ) k)])
  have hAfter:S₀<S:=hLate hS Ω μ u φQ Φ G hPrefix hζ hTol hCross
  obtain ⟨hPos,hBound⟩:=OriginalReceiverCrossingAmplitude.on_material_prefix u ha₀ hC₀ hSource
    hL0 (hr.trans hr₀1) hb hS hE.le hE1 Ω μ φQ Φ G hPrefix hEarly hh hCross
  have hPaid:=hPrices (timeRatio_pos q L k) hr hAfter.le
  refine ⟨hPos,?_⟩
  linarith only [hBound,hPaid]

open ConfigurationField ClusterCorrectedTransport CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchySourceCurrentWeightedDefectC1
open QuietHierarchyEulerParameterFamily (Parameters)

/-- The early primitive is derived from the original transported histories.
All thresholds precede the cutoff and the supplied crossing; the actual
inherited amplitude and residual allowance are the only remaining prices. -/
theorem on_original_crossing {q B δ rn C ε η A Mr hStar C₀ err:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (hrnmax:rn≤1/16) (hC:1≤C)
    (hA:0≤A) (hMr:0≤Mr) (hh:0<hStar) (hC₀:0≤C₀) (hErr:0<err):
    ∀ᶠ L:ℝ in atTop, ∀ {T:ℝ},0<T→T≤1→
    ∀(degrees:Finset ℕ),QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀ {N:ℕ}{hq₀:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {p:Parameters q L B N}{u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    QuietData q L B δ rn C N eQ p→TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    LowerMatchingData q L B N p u eQ eT→
    ∀ {K a₀:ℝ},a₀<0→TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u→
    ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→
    let τ:=tau q L n
    let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
    let Z:=TransportedCanonicalReference.reference 1 (Ω 1)
    (∀t∈Icc (0:ℝ) T,∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F
      (fun _ t=>Z t+(R L j:Plane)) t≤δ*R L j)→
    (∀t∈Icc (0:ℝ) T,axes q L n (μ 1) t∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,SourceSupportRadiusContinuity.rawRadius (μ₀ n) F
      (centers (μ 1 n)) t≤d q L n*(rn/2))→
    (∀t∈Icc (0:ℝ) T,(∑i:Fin 4,variance (μ 1 n i t))≤8*C*(a q L n)^2)→
    ∀te S:ℝ,0≤te→0≤S→te+τ*S≤T→te/τ≤1→
    ∀ {Λ θ ζ tol Cz ent Cstar:ℝ},
    ∀(φQ:ℝ→ℝ)(Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ)
    (G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→WeightedWienerSpace.Space ℤ),
    SelectedMaterialSignedGrowth.Prefix q L Λ te S θ ζ tol Cz Mr ent A Cstar hStar N n Ω μ u φQ Φ G→
    ζ≤ReceiverShootingPhaseInterval.mStar/(32*Cz)→
    tol≤ReceiverShootingPhaseInterval.mStar/(32*(1+Cstar))→
    let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
    let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    let phase:=MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ
    let EU:=(ReceiverMaterialSupremum.errors (epsilon q L n)
      (ReceiverMaterialSupremum.components q L (1/4) Λ te S n μ Φ G rate)).1
    Δ S=hStar→
    let amp:=(epsilon q L n)⁻¹*hStar*weight rate S
    0<amp ∧ |amp-H phase|≤|Δ 0|/epsilon q L n+Cz*ζ+tol*(1+EU)+err:=by
  obtain ⟨Cr,hCr,M,hM,hOriginal⟩:=OriginalReceiverEarlyRate.exists_constants
  obtain ⟨b,hb,E,hE,hE1,hUniform⟩:=uniform_on_material_prefix hq hA hMr hh hC₀ hErr
  have hCr0:0≤Cr:=zero_le_one.trans hCr
  filter_upwards [hOriginal hq hδ hδmax hrn hrnmax hC,
    OriginalReceiverEarlyRate.fixed_early_price_small (M:=M) (B:=B) (C:=C) (b:=b) hq hCr0 hA hE,
    hUniform] with L hOrig hPaid hAmp
  intro T hT hT1 degrees hNumeric N hq₀ eQ p u eT hQuiet hTag hLower K a₀ ha₀ hSource ψ n hn
  dsimp only
  intro hMacro hChart hCore hVar te S hte hS hEnd hAge Λ θ ζ tol Cz ent Cstar φQ Φ G hPrefix hζ hTol hCross
  let τ:=tau q L n
  let μ:=fun h:Fin 2=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Ω:=fun h:Fin 2=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let rate:=OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  let Δ:=MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let pₑ:=fun h s=>ActualReceiverShapeBounds.state q L n (μ h) (time te τ s)
  have ht {s:ℝ} (hs:s∈Icc (0:ℝ) S):time te τ s∈Icc (0:ℝ) T:=
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L n).le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L n).le)).trans hEnd⟩
  have hDifference (s:ℝ) (hs:s∈Icc (0:ℝ) S):Δ s=(pₑ 1 s).2.1-(pₑ 0 s).2.1:=by
    have hShapeT:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 1) (hChart _ (ht hs))
    have hShapeQ:=QuietReceiverRigidChart.parameters_shape (Φ (Fin.last n) 0)
      (interior_subset (hQuiet.2.2.2.2.2.2.2.2.2.2 _ ⟨(ht hs).1,(ht hs).2.trans hT1⟩ n).1)
    change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time te τ s)).1.2.1-
      (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te τ s)).1.2.1=_
    change (HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time te τ s)).1=
      ActualReceiverShapeBounds.state q L n (μ 0) (time te τ s) at hShapeQ
    rw [hShapeT,hShapeQ]
  obtain ⟨_,hUpper,_,_⟩:=hPrefix.2.2.2.2.2.2.2.2.2.2.2 hζ hTol
  have hBoot:∀s∈Icc (0:ℝ) (min b S),weight rate s*|(pₑ 1 s).2.1-(pₑ 0 s).2.1|≤A*epsilon q L n:=by
    intro s hs
    rw [←hDifference s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩]
    exact hUpper s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have hRateData:=hOrig hT hT1 degrees hNumeric hQuiet hTag hLower ψ n hn
    hMacro hChart hCore hVar te S b A hte hS hEnd hAge hb hA hBoot
  have hEarly:∀s∈Icc (0:ℝ) (min b S),|∫v in 0..s,rate v-lambda|≤E:=by
    intro s hs
    exact (hRateData.2.2.2 s hs).trans (hPaid n)
  exact hAmp hS u ha₀ hSource Ω μ φQ Φ G hPrefix hζ hTol hEarly hCross

end EulerLean.Patch.OriginalReceiverUniformAmplitude
