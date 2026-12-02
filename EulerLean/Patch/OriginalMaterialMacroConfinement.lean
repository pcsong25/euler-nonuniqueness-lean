import EulerLean.Scales.OriginalMacroConfinementScale
import EulerLean.Patch.HierarchyCentroidReferenceDriftC1
import EulerLean.Patch.OriginalFamilyAdjacentRadius
import EulerLean.Patch.TriggeredHierarchyCommonMacroPrefixC1

/-! Physical confinement in Proposition 4.5, measured from the genuine
common reference and original disks. The velocity comparison holds across
every change of stage and the integration starts at physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMaterialMacroConfinement
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales OriginalMacroConfinementScale
open TransportMoment CorrectedEnergyStatic ClusterCorrectedTransport
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- On every tested physical prefix the ordinary weak enclosing disks,
separation, and core bounds yield a strictly smaller enclosing disk for
all original components at every time. The coefficient is fixed before
all scales, finite families, angles and stages. -/
theorem eventually_confined {q B δ σ : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hσ : 0<σ) (hσ₁ : σ≤1) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop,(∀ j : ℕ,B*ReferenceBox.width q L j<1/16) →
    ∀ {N : ℕ} {hq₀ : 1<q} (p : Parameters q L B N)
      {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p v e → ∀ ψ T : ℝ,T≤1 →
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    let macroR := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane))
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j))
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,macroR j t≤δ*R L j) →
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,∀ i l : Fin 4,l≠i → σ*d q L j≤‖centers (μ j) i t-centers (μ j) l t‖) →
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,core j t≤σ*d q L j/32) →
    (∀ t∈Icc (0:ℝ) T,∀ j≤N,∀ i : Fin 4,
      ‖centers (μ j) i t-(Z t+(R L j:Plane))‖≤speed q L σ j*t+3*(δ/4)*R L j/4) ∧
    ∀ t∈Icc (0:ℝ) T,∀ j≤N,macroR j t<δ*R L j/2 := by
  filter_upwards [eventually_paid hq hσ hσ₁ hδ v] with L hPay
  obtain ⟨hL,hScale,hMargin,hInit,hFinal⟩ := hPay
  intro hWidth N hq₀ p e hTag ψ T hT₁
  dsimp only
  intro hMacro hGap hCore
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Z := TransportedCanonicalReference.reference 1 Ω
  let Ω₀ := TriggeredHierarchyInitialData.initial q L B p v ψ
  obtain ⟨hF,hΩ,h1,hTop,hPartition,hTr,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v hTag ψ
  have hTime {t:ℝ} (ht:t∈Icc (0:ℝ) T) : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT₁⟩
  have hReg (k:ℕ) (hk:k≤N) := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L k) hF hΩ h1 hTop
    (μ k) (μ₀ k) (hTr k) (fun i=>(hProps k hk i).1) (fun i=>(hProps k hk i).2.1)
    (fun i=>(hProps k hk i).2.2.1) (fun i=>(hProps k hk i).2.2.2.1)
    (fun i=>(hProps k hk i).2.2.2.2.1) (fun i=>(hProps k hk i).2.2.2.2.2) (R L k:Plane)
  have hCarrier (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) :=
    ((hReg k hk).2.2.2.2.2.1 t (hTime ht) _ (mul_nonneg hδ.le (R_pos L k).le)).mp (hMacro t ht k hk)
  have hLocal (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) :=
    ((hReg k hk).2.2.2.2.1 t (hTime ht) _ (by positivity [d_pos q L k] : 0≤σ*d q L k/32)).mp (hCore t ht k hk)
  have hRef := TransportedCanonicalReference.bounds (q:=(3:ℝ))
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ (ENNReal.ofReal 3) volume).toReal)
    zero_lt_one (by norm_num) hF hΩ h1 hTop le_rfl
  obtain ⟨_,_,_,hPrefix,_,_,hStart⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix
    (p:=p) (v:=v) hq (L_pos_of_log_eight_le hL).le (by positivity : 0<δ/4) hWidth hInit hTag
  have hZero : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hCenter (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4) :
      ‖centers (μ k) i t-(Z t+(R L k:Plane))‖≤speed q L σ k*t+3*(δ/4)*R L k/4 := by
    let b := centroid (μ k i)
    have hAC : AbsolutelyContinuousOnInterval b 0 1 := (hReg k hk).2.2.2.2.2.2.1 i
    have hRefAC : AbsolutelyContinuousOnInterval Z 0 1 := hRef.2.2.1
    have hWAC : AbsolutelyContinuousOnInterval (fun s=>b s-Z s) 0 t := (hAC.sub hRefAC).mono (by
      rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (hTime ht).2)
    have hJet : ∀ᵐ s∂((volume:Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt (fun z=>b z-Z z) (deriv b s-canonicalVelocity (Ω s) (Z s)) s ∧
        ‖deriv b s-canonicalVelocity (Ω s) (Z s)‖≤speed q L σ k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s∈Icc (0:ℝ) T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      have hs₁ : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le (hTime ht).2⟩
      have hj := HierarchyCentroidReferenceDriftC1.at_time zero_lt_one hq hL hScale hδ.le hδmax hσ hσ₁ hMargin
        hk strength (fun l=>by fin_cases l <;> norm_num [strength]) i hF hΩ h1 hTop μ μ₀ (fun j _=>hTr j) hPartition.eventuallyEq
        (fun j hj l=>(hProps j hj l).1) (fun j hj l=>(hProps j hj l).2.1)
        (fun j hj l=>(hProps j hj l).2.2.1) (fun j hj l=>(hProps j hj l).2.2.2.1)
        (hProps k hk i).2.2.2.2.1 (hProps k hk i).2.2.2.2.2 s hs₁ (Z s) (hCarrier s hsT)
        (fun j hj=>hGap s hsT k hk i j (Finset.mem_erase.mp hj).1) (hLocal s hsT k hk)
      obtain ⟨_,_,_,_,_,_,_,_,hb,hDrift⟩ := hj
      exact ⟨hb.differentiableAt.hasDerivAt.sub (hRef.2.2.2 s (hTime hsT)).1,hDrift⟩
    have hMove := Flow.norm_sub_le_of_ac_ae_hasDerivAt ht.1 (speed_nonneg (q:=q) (L:=L) hσ k) hWAC hJet
    have hInitCar : ∀ᵐ x∂(volume:Measure Plane),x∉Metric.closedBall (Z 0+(R L k:Plane)) (3*(δ/4)*R L k/4) → μ k i 0 x=0 := by
      simpa only [μ,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk] using
        (hStart ψ 0 ⟨le_rfl,hPrefix.le⟩ ⟨k,Nat.lt_succ_of_le hk⟩ i).1
    have hi := ActiveTransportTransfer.properties_of_original_transport (hF.inverse_at 0 hZero)
      (hTr k i 0 hZero) (memLp_one_iff_integrable.mp (hProps k hk i).1) (hProps k hk i).2.2.1
    have hTop0 := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr k i) (hProps k hk i).2.1 0 hZero).1
    have hInitBound := (SourceProbabilityCentroidBall.centroid_mem_closedBall (memLp_one_iff_integrable.mpr hi.1) hTop0
      hi.2.1 (hi.2.2.trans (hProps k hk i).2.2.2.1) (by positivity [R_pos L k]) hInitCar).2.1
    change ‖b 0-(Z 0+(R L k:Plane))‖≤_ at hInitBound
    rw [sub_zero] at hMove
    change ‖b t-(Z t+(R L k:Plane))‖≤_
    rw [show b t-(Z t+(R L k:Plane))=((b t-Z t)-(b 0-Z 0))+(b 0-(Z 0+(R L k:Plane))) by abel]
    exact (norm_add_le _ _).trans (add_le_add hMove hInitBound)
  refine ⟨hCenter,?_⟩
  intro t ht k hk
  let r := σ*d q L k/32
  let radius := r+speed q L σ k+3*(δ/4)*R L k/4
  have hRad : 0≤radius := by dsimp only [radius,r];positivity [speed_nonneg (q:=q) (L:=L) hσ k,d_pos q L k,R_pos L k]
  apply lt_of_le_of_lt (((hReg k hk).2.2.2.2.2.1 t (hTime ht) radius hRad).mpr ?_) (hFinal k)
  intro i
  filter_upwards [hLocal t ht k hk i] with x hx hOut
  apply hx
  intro hIn
  apply hOut
  rw [Metric.mem_closedBall,dist_eq_norm] at hIn ⊢
  have hLe := (norm_sub_le_norm_sub_add_norm_sub x (centers (μ k) i t) (Z t+(R L k:Plane))).trans
    (add_le_add hIn (hCenter t ht k hk i))
  have hTimeBound := mul_le_of_le_one_right (speed_nonneg (q:=q) (L:=L) hσ k) (hTime ht).2
  dsimp only [radius,r]
  linarith only [hLe,hTimeBound]

end EulerLean.Patch.OriginalMaterialMacroConfinement
