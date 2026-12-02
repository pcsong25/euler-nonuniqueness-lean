import EulerLean.Patch.OriginalAmplificationAdvance

/-! Obtain the entire original material arc and its continuous measured
section on the surviving real interval. The extension to the real line
uses its continuous interval projection, fixing every surviving input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalAmplificationMeasuredArc
open Set Filter Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open OriginalReceiverStoppedCharts OriginalFirstReceiverCrossing OriginalSectionTimeContinuity
open OriginalFirstCompactArc OriginalMeasuredSectionContinuity OriginalMaterialDonorQuery
open OriginalPhysicalPhaseRestriction OriginalAmplificationState OriginalAmplificationAdvance
open OriginalDescendingCompactArc OriginalDescendingArcFamily OriginalDescendingReceiverEntry
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedCurrentConcentrationC1
open scoped Topology

def positiveTime {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (ψ : ℝ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  firstTime (physicalDifference s.q s.L n (f.tags (ψ x))) s.hStar

/-- All times, supports, axes and measured radii are those of the given
real-parameter Euler family. The error tolerance is the original arc's
tolerance; a subsequent direction comparison may use a larger price. -/
def ArcFamily {s : Settings} {N : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (ψ : ℝ→ℝ)
    (k : ℕ) (arcTarget : ℝ) (sout : ℝ→ℝ) : Prop :=
  let n := k+1
  let τ := tau s.q s.L n
  let ta := positiveTime f ψ n
  let tout := fun x=>time (ta x) τ (sout x)
  let μ := fun x=>f.tags (ψ x)
  let Ω := fun x=>f.vorticities (ψ x)
  let μ₀ := fun x=>f.initialTags (ψ x)
  Continuous ψ ∧ Continuous ta ∧ Continuous sout ∧ Continuous tout ∧ ∀ x,
    0<ta x ∧ time (ta x) τ s.P.Tplus≤s.Cs*OriginalSectionSchedule.duration s.q s.L n N ∧
    physicalDifference s.q s.L n (μ x) (ta x)=s.hStar ∧
    (∀ t∈Icc (0:ℝ) (ta x),region s.q s.L s.δ s.rn s.C n (Ω x 1) (μ x 1) (μ₀ x) Weak t) ∧
    (∀ t∈Icc (0:ℝ) (ta x),∀ j≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ x j)
      (IntervalContinuousFlow.forward 1 (fun z=>canonicalVelocity (Ω x 1 z)))
      (fun _ z=>TransportedCanonicalReference.reference 1 (Ω x 1) z+(R s.L j:Plane)) t≤s.δ*R s.L j) ∧
    ArcData s.q s.L s.δ s.rn s.ap s.c s.C s.Cfr s.hStar s.sEnt s.P.Tplus s.P.Ta s.P.b s.P.δarc s.P.cstar
      s.P.Cgeometry s.P.CArc s.P.Ctime s.P.Cstate s.K s.P.Rpair s.P.Cpair s.P.Cgrowth arcTarget (ta x) N k
      (Ω x) (μ x) (μ₀ x) s.P.reference s.u s.P.rotation ∧
    sout x∈Ioo (s.P.Ta-s.P.b) (s.P.Ta+s.P.b) ∧ measuredRadius s.q s.L (ta x) n (μ x 1 n) (sout x)=8*s.K^2 ∧
    (∃ speed>0,HasDerivAt (measuredRadius s.q s.L (ta x) n (μ x 1 n)) speed (sout x)) ∧
    (∀ z∈Icc (0:ℝ) (s.P.Ta+s.P.b),measuredRadius s.q s.L (ta x) n (μ x 1 n) z=8*s.K^2 ↔ z=sout x) ∧
    0<tout x ∧ tout x≤s.Cs*OriginalSectionSchedule.duration s.q s.L n N ∧
    Entry s.q s.L s.δ s.rn s.ap s.C s.hStar (tout x) N k (Ω x) (μ x) (μ₀ x) ∧
    ∃ Φ : ℝ→ℝ,(∀ t∈Icc (0:ℝ) (ta x),axes s.q s.L n (μ x 1) t=FullChartSmooth.inverseTuple
      ((action s.q s.L n (μ x 1) t,unstable s.q s.L n (μ x 1) t,stable s.q s.L n (μ x 1) t),(Φ t,offset s.q s.L n (μ x 1) t))) ∧
    ∃ ζ≥(0:ℝ),ζ+(eta s.q s.L n)^2≤arcTarget ∧
      History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N k
        ⟨ta x,sout x,s.P.Tplus,s.P.Cgeometry,s.P.Rpair,s.P.Cpair,s.P.Cgrowth,ζ,Circle.exp (Φ (ta x))*s.P.rotation⟩
        (Ω x 1) (μ x 1) (μ₀ x) s.u

theorem eventually_family (b : Settings) {a : ℝ} (hq : 3≤b.q) (hδ : 0<b.δ) (hδ₁ : b.δ≤1/64)
    (hrn : 0<b.rn) (hr : b.rn≤b.ap/64) (hap : 0<b.ap) (hap₁ : b.ap≤1/2)
    (hc : b.c≤b.ap/4) (hC : 1≤b.C) (hK : 16≤b.K) (hh : 0<b.hStar) (he : 0<b.sEnt)
    (hEnt : ∀ i,0≤b.ent i) (hP : ReferenceData b.hStar b.K b.ap b.rn a b.u b.P) :
    ∀ᶠ L : ℝ in atTop,let s:=atScale b L
    ∀ {N k : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ),Continuous shoot → k+1<N →
    ∀ {ε η threshold arcTarget : ℝ} (degrees : Finset ℕ),QuietNumericalData s.q L s.B ε s.δ s.rn η (2*s.C) degrees →
    QuietData s.q L s.B s.δ s.rn s.C N f.quiet f.p → TriggeredHierarchyEulerParameterFamily.TagData f.p (s.u 0) f.triggered →
    LowerMatchingData s.q L s.B N f.p s.u f.quiet f.triggered →
    SelectedCurrentConcentrationCapability s.q L s.B s.δ s.rn s.c s.C s.Cfr s.hStar s.sEnt N f.p s.u f.quiet f.triggered →
    Ready s.q L s.B s.δ s.rn s.ap s.c s.C s.Cfr s.hStar s.sEnt s.K threshold arcTarget s.u s.P N f.quiet f.p f.triggered →
    EntrySmall s.q L s.B s.C threshold → s.Cs*OriginalSectionSchedule.duration s.q L (k+1) N<1 →
    ∀ (J : Frame) (hState : State f shoot (k+1) J),
    let ψ := shoot ∘ parameter J.left J.right hState.2.2.1.1.le
    ∃ sout : ℝ→ℝ,ArcFamily f ψ k arcTarget sout := by
  have hArc := (hP.2.2.1.trans hP.2.2.2.2.1).le
  have hCs := OriginalReceiverSectionSchedule.coefficient_nonneg (lam:=lambda) (c:=ReceiverShootingPhaseInterval.cw) (hStar:=b.hStar) (hEnt 0) hArc
  filter_upwards [eventually_after_section (B:=b.B) (Cfr:=b.Cfr) hq hδ hδ₁ hrn hr hap hap₁ hc hC hh he hCs b.u b.P hArc,
    eventually_continuous_positive (X:=ℝ) (B:=b.B) hq hδ hδ₁ hrn hr hap hap₁ hC hh b.u] with L hMake hCont
  let s := atScale b L
  dsimp only
  intro N k hq₀ f shoot hShoot hk ε η threshold arcTarget degrees hNum hQ hTag hMatch hConc hReady hSmall hUnit J hState
  let n:=k+1
  let i:=kind N n
  let clip:=parameter J.left J.right hState.2.2.1.1.le
  let ψ:=shoot ∘ clip
  let te:=fun x=>exitTime s.q L n (J.donors (clip x) n)
  let ta:=positiveTime f ψ n
  have hψ : Continuous ψ := hShoot.comp (continuous_parameter _)
  have hOld (x:ℝ) := hState.2.2.2.2.2 (clip x) (parameter_mem _ x)
  have hPast (x:ℝ) := (hOld x).2.2.2.2.2.2.2.2.2
  let nF : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hk.le⟩
  have hta := (hCont (ent:=s.ent i) (V:=s.deadline N n) (Tplus:=s.P.Tplus) (Cs:=s.Cs)
    degrees hNum f.p f.quiet f.triggered hQ hTag hMatch ψ te hψ nF hk hPast).1
  have hData (x:ℝ) := hMake degrees hNum f.p f.quiet f.triggered hQ hTag hMatch hConc hReady hSmall
    (ψ x) J.quietPhase (J.donors (clip x)) hk (hEnt i) hUnit (hOld x).2.2.2.2.1
    (hOld x).2.2.2.2.2.2.2.2.1 (hPast x)
  obtain ⟨sout,hS,hT,hRows⟩ := measured_histories hq hδ hδ₁ hrn hr hap hap₁ hC hK hk degrees hNum b.u b.P hP
    f.p f.quiet f.triggered hQ hTag hMatch hReady hSmall ψ ta hψ hta hUnit (by
      intro x
      obtain ⟨_,_,ht,hSch,hD,_,hW,_⟩ := hPast x
      exact ⟨ht.1,hSch,hD,hW,hData x⟩)
  refine ⟨sout,hψ,hta,hS,hT,?_⟩
  intro x
  obtain ⟨_,_,ht,hSch,hD,_,hW,_,_,hM⟩ := hPast x
  exact ⟨ht.1,hSch,hD,hW,hM,hData x,hRows x⟩

end EulerLean.Patch.OriginalAmplificationMeasuredArc
