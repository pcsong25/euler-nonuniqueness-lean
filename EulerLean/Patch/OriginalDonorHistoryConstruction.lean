import EulerLean.Patch.OriginalDonorHistoryWindow
import EulerLean.Patch.OriginalFirstCompactArc
import EulerLean.Patch.OriginalFixedOrdinaryArcFamily
import EulerLean.Patch.OriginalMeasuredSectionContinuity

/-! Construct later donor histories from the original material solutions.
At an ordinary level the supplied measured radius time determines the
section uniquely; the signed section determines the incoming chart. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDonorHistoryConstruction
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open MaterialGeometricFirstExit MaterialCombinedGeometricStop OriginalMaterialDonorQuery
open OriginalActivatedGeometryContinuation OriginalStageSeparation OriginalFixedOrdinaryArcFamily
open OriginalDonorHistoryWindow OriginalFirstCompactArc OriginalMeasuredSectionContinuity
open SourceNormalizationJetsC1 OriginalOrdinaryArcStages HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

/-- The top section takes place at zero with its original prescribed rotation. -/
theorem top {q L B δ rn ap K Rp Cp Cg Ccover : ℝ} {m : ℕ} {hq₀ : 1<q}
    (hRp : Rp≤ap/64) (hap : ap≤1/2) (hCover : 0≤Ccover)
    (p : Parameters q L B (m+1)) (u : ℝ→VortexState)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hTop : OriginalMixedTopPastCoverage.OnFamily q L B δ rn ap Rp Cp Cg K (m+1) p u e) (ψ : ℝ) :
    History q L δ rn ap K Ccover (m+1) m ⟨0,0,0,0,Rp,Cp,Cg,0,Circle.exp ψ⟩ (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ)
      (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ) u := by
  simp only [History,exitTime,time,mul_zero,add_zero,zero_add,sub_zero]
  refine ⟨le_rfl,le_rfl,by linarith only [hRp,hap],le_rfl,hCover,fun h=>(lt_irrefl _ h).elim,?_⟩
  intro H hH hH₁ hM hOther
  obtain ⟨hData,hThrough,hRaw⟩ := hTop ψ H hH hH₁ hM (fun t ht j hj=>hOther t ht j hj.le hj.ne)
  refine ⟨hThrough m rfl Ccover hCover H le_rfl,?_,?_⟩
  · intro t ht
    obtain ⟨hCore,_,hPair,_⟩ := hRaw m rfl Ccover hCover H le_rfl t ht
    exact ⟨hCore.trans_le (mul_le_mul_of_nonneg_left hRp (d_pos q L _).le),fun i l hil=>hPair i l hil.symm⟩
  · intro _
    obtain ⟨_,_,hStage,hFull⟩ := hData.2.2.2.2.2 m rfl 0
    exact ⟨hStage,hFull⟩

/-- The literal positive hit, original small-chart history and actual coupled arc
supply the donor for every later query at this same measured outgoing time. -/
theorem of_arc {q L B δ rn ap c C Cfr hStar sEnt K a ε η threshold target ta sout : ℝ}
    {N k : ℕ} {hq₀ : 1<q} (hq : 3≤q) (hδ : 0<δ) (hδ₁ : δ≤1/64)
    (hrn : 0<rn) (hap : 0<ap) (hap₁ : ap≤1/2) (hr : rn≤ap/64)
    (hC : 1≤C) (hK : 16≤K) (hta : 0<ta) (hk : k+1<N)
    (degrees : Finset ℕ) (hNum : QuietNumericalData q L B ε δ rn η (2*C) degrees)
    (u : ℝ→VortexState) (P : Arc) (hP : ReferenceData hStar K ap rn a u P)
    (p : Parameters q L B N)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn C N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch : LowerMatchingData q L B N p u eQ eT) (hReady : Ready q L B δ rn ap c C Cfr hStar sEnt K threshold target u P N eQ p eT)
    (hSmall : EntrySmall q L B C threshold) (ψ : ℝ) :
    let n := k+1
    let τ := tau q L n
    let Ω := fun b : Fin 2=>if b=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    time ta τ P.Tplus≤1 → sout∈Ioo (P.Ta-P.b) (P.Ta+P.b) →
    measuredRadius q L ta n (μ 1 n) sout=8*K^2 →
    physicalDifference q L n μ ta=hStar →
    (∀ t∈Icc (0:ℝ) ta,region q L δ rn C n (Ω 1) (μ 1) μ₀ Weak t) →
    ArcData q L δ rn ap c C Cfr hStar sEnt P.Tplus P.Ta P.b P.δarc P.cstar P.Cgeometry P.CArc P.Ctime
      P.Cstate K P.Rpair P.Cpair P.Cgrowth target ta N k Ω μ μ₀ P.reference u P.rotation →
    ∃ Φ : ℝ→ℝ, (∀ t∈Icc (0:ℝ) ta,axes q L n (μ 1) t=FullChartSmooth.inverseTuple
      ((action q L n (μ 1) t,unstable q L n (μ 1) t,stable q L n (μ 1) t),(Φ t,offset q L n (μ 1) t))) ∧
      ∃ ζ≥(0:ℝ),ζ+(eta q L n)^2≤target ∧
      History q L δ rn ap K P.Ccover N k ⟨ta,sout,P.Tplus,P.Cgeometry,P.Rpair,P.Cpair,P.Cgrowth,ζ,
        Circle.exp (Φ ta)*P.rotation⟩ (Ω 1) (μ 1) μ₀ u := by
  dsimp only
  intro hH₁ hSo hRad hCross hW hArc
  obtain ⟨_,_,hTa,_,hLong,_,hbTa,hTaB,_,_,hδarc,_,hGeo,_,_,_,hRp,_,hRap,_,_,_,_,_,_,hCover,hGC,hDiameter⟩ := hP
  have hTplus := (hTa.trans hLong).le
  have hCg : 0≤P.Cgeometry := (by norm_num : (0:ℝ)≤4).trans hGeo
  have hRtwo : P.Rpair≤2 := by linarith only [hRap,hap₁]
  let n := k+1
  let τ := tau q L n
  let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Aend := time ta τ P.Tplus
  let hs := fun t (ht:t∈Icc (0:ℝ) ta)=>hW t ht (Fin.last n)
  obtain ⟨hLower,_,hHigher,_,hMacro,_,Φ,hΦ,hInherited,hFull⟩ := hArc
  have hh := OriginalOrdinaryDonorHistory.on_original_histories hq hδ hδ₁ hrn hap hap₁ hr hC hta hTplus hH₁ hk
    hbTa hTaB hK hRp hRap hCover hδarc.le hCg hGC degrees hNum P.reference u P.rotation eQ p eT hQ hTag hMatch ψ Φ hSmall
    (hReady.1 ψ) hInherited (fun t ht j hj=>(hMacro t ht j hj).le.trans (half_le_self (mul_nonneg hδ.le (R_pos L j).le)))
    (fun t ht=>(hs t ht).2.2.2) (fun t ht=>(hs t ht).1) (fun t ht=>(hs t ht).2.2.1) (by
      intro t ht j hj _
      by_cases h : j≤k
      · have w := hLower t ht ⟨j,Nat.lt_succ_of_le h⟩
        exact Or.inl ⟨w.2.2.2,w.1.trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)⟩
      · have w := hHigher t ht j hj (lt_of_not_ge h)
        exact Or.inr ⟨w.2,w.1⟩) hΦ hCross hFull (by
      intro t ht
      have w := hHigher t ht n hk.le (Nat.lt_succ_self k)
      exact ⟨w.1,fun i l hil=>by simpa only [n,mul_comm (d q L (k+1)) (ap/2)] using w.2 i l hil.symm⟩) hDiameter
  obtain ⟨_,s,hs',hRs,hCompact,hFuture⟩ := hh
  let ν := SourceNormalizationExteriorC1.components ta τ (d q L n) (μ 1 n)
  let Y := fun z i=>centers ν i z-SourceRigidResidual.mean (fun l=>centers ν l z)
  let ref := SourceArcCenteredReference.reference (Circle.exp (Φ ta-0)) P.reference
  let ρ := SourceArcErrorSmall.errorBound q L P.cstar P.Cgeometry (8*(P.CArc+C)) n
  let Δ := (‖Y 0-ref 0‖+P.Tplus*ρ)*Real.exp (3/P.cstar^2*P.Tplus)
  let E := max ((eta q L n)^2) (4*(P.Cstate*Δ))
  obtain ⟨_,_,z,_,_,_,hUnique,_,_,hPaid,_⟩ := hFull
  have hsout : 0<sout := (sub_pos.mpr hbTa).trans hSo.1
  have hsPos : 0<s := (sub_pos.mpr hbTa).trans hs'.1
  have heq := (hUnique s ⟨hsPos.le,hs'.2.le⟩ hRs).trans (hUnique sout ⟨hsout.le,hSo.2.le⟩ hRad).symm
  subst s
  let ζ := E-(eta q L n)^2
  have hE : ζ+(eta q L n)^2=E := sub_add_cancel _ _
  refine ⟨Φ,hΦ,ζ,sub_nonneg.mpr (le_max_left _ _),hE.le.trans hPaid,?_⟩
  refine ⟨hta.le,hsout.le,hRtwo,hCg,hGC,fun _=>hCompact,?_⟩
  intro H hH hH₁ hM hOthers
  obtain ⟨hThrough,hStrict,hStage⟩ := hFuture H hH hH₁ hM hOthers
  refine ⟨hThrough,?_,?_⟩
  · intro t ht
    have w := hStrict t ht
    exact ⟨w.1,fun i l hil=>by simpa only [n,mul_comm (d q L (k+1)) (ap/2)] using w.2 i l hil.symm⟩
  · intro hte
    let te := time ta τ sout
    have hτ : 0<τ := tau_pos q L n
    have hEnd : te+τ*((H-te)/τ)=H := by rw [mul_div_cancel₀ _ hτ.ne'];ring
    have hp := hStage ((H-te)/τ) (div_nonneg (sub_nonneg.mpr hte.le) hτ.le) hEnd.le
    change MatchedTriggeredOutgoingImpulse.OutgoingStageData q L H te ((H-te)/τ) rn ap P.Rpair P.Cpair
      P.Cgrowth K (ζ+(eta q L n)^2) N n (eT ψ).vorticity (μ 1) u (Circle.exp (Φ ta)*P.rotation) ∧ _
    rw [hE]
    have hRot : Circle.exp (Φ ta)*P.rotation=Circle.exp (Φ ta-0)*P.rotation := by rw [sub_zero]
    rw [hRot]
    exact hp

end EulerLean.Patch.OriginalDonorHistoryConstruction
