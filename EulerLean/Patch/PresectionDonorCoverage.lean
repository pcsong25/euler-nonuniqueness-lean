import EulerLean.Patch.PresectionReceiverTail
import EulerLean.Patch.TriggeredHierarchySourceBoxGroupedCostC1

/-! Printed pp. 35–39, 43–45, 55. Put a previously traversed bounded
arc and an outgoing material section on the original common time axis. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionDonorCoverage
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open PresectionReceiverTail
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem shorter {q L C S : ℝ} {j : ℕ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (h : CompactThrough q L C S j μ)
    {t : ℝ} (ht : t ≤ S) : CompactThrough q L C t j μ :=
  ⟨fun s hs => h.1 s ⟨hs.1,hs.2.trans ht⟩,fun s hs => h.2 s ⟨hs.1,hs.2.trans ht⟩⟩

/-- On the saddle segment use its physical chart. On the connecting
arc undo the spatial dilation on each true tagged centroid. The actual
arc tube and its uniform diameter give compactness right up to the
measured outgoing time without a moment or impulse hypothesis. -/
theorem through_arc {q L B C δarc ta sout Tplus : ℝ} {N j : ℕ} {hq₀ : 1 < q}
    (hC : 2 ≤ C) (hδ : 0 ≤ δarc) (_hta : 0 ≤ ta) (_hsout : sout ∈ Icc (0:ℝ) Tplus) (hj : j ≤ N)
    (hEnd : time ta (tau q L j) sout ≤ 1)
    (p : Parameters q L B N) (v₀ : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v₀ e) (ψ : ℝ) (u : ℝ → VortexState) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
    let D := d q L j
    let τ := tau q L j
    let te := time ta τ sout
    let ν := SourceNormalizationExteriorC1.components ta τ D (μ j)
    let Y := fun s i => TransportMoment.centroid (ν i) s-SourceRigidResidual.mean (fun l => TransportMoment.centroid (ν l) s)
    let arc := SourceArcSetGeometry.arcSet Tplus (fun z => centralState (u z).1 (u z).2)
    (∀ y : Configuration, Metric.infDist y arc ≤ 2*δarc → ∀ i l, ‖y i-y l‖ ≤ 2*C) →
    (∀ s ∈ Icc (0:ℝ) sout, Metric.infDist (Y s) arc ≤ δarc/2) →
    (∀ w ∈ Icc (0:ℝ) ta, HierarchySourceCurrentWeightedDefectC1.axes q L j μ w ∈ SourceQuietChartClosure.sourceBox) →
    (∀ w ∈ Icc (0:ℝ) te, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ j i w)) D → μ j i w x=0) →
    CompactThrough q L C te j μ := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
  let D := d q L j
  let τ := tau q L j
  let ν := SourceNormalizationExteriorC1.components ta τ D (μ j)
  let Y := fun s i => TransportMoment.centroid (ν i) s-SourceRigidResidual.mean (fun l => TransportMoment.centroid (ν l) s)
  have hD : 0 < D := d_pos q L j
  have hτ : 0 < τ := tau_pos q L j
  intro hGeom hTube hBox hCore
  refine ⟨hCore,?_⟩
  intro t ht i l
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hEnd⟩
  by_cases hbefore : t ≤ ta
  · obtain ⟨_,_,hDiam,_⟩ := TriggeredHierarchySourceBoxGroupedCostC1.at_time p v₀ he ψ t ht1 j hj
      (hCore t ht) (hBox t ⟨ht.1,hbefore⟩)
    exact (hDiam i l).trans (by nlinarith only [mul_le_mul_of_nonneg_right hC hD.le])
  let σ := (t-ta)/τ
  have hσ : σ ∈ Icc (0:ℝ) sout := ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hbefore)) hτ.le,
    (div_le_iff₀ hτ).mpr (by dsimp only [time] at ht; linarith only [ht.2])⟩
  have hTime : time ta τ σ=t := by dsimp only [time,σ]; field_simp [hτ.ne']; ring
  have hY := hGeom (Y σ) ((hTube σ hσ).trans (by linarith only [hδ])) i l
  obtain ⟨hF,_,_,_,_,hTr,hInit,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v₀ he ψ
  have hEq (a : Fin 4) : center (μ j a t)=D • TransportMoment.centroid (ν a) σ := by
    have hTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hF (hTr j a) (hInit j hj a).2.1 t ht1).1
    have hm := (SourceProbabilityMoments.centroid hD hTop (hCore t ht a)).2.2
    change center (μ j a t)=D • center (CanonicalSpatialRescaling.density D 1 (μ j a (time ta τ σ)))
    rw [hTime,hm,smul_smul,mul_inv_cancel₀ hD.ne',one_smul]
  change ‖center (μ j i t)-center (μ j l t)‖ ≤ 2*C*D
  dsimp only [Y] at hY
  rw [sub_sub_sub_cancel_right] at hY
  rw [hEq i,hEq l,←smul_sub,norm_smul,Real.norm_of_nonneg hD.le]
  exact (mul_le_mul_of_nonneg_left hY hD.le).trans_eq (by ring)

/-- A fixed previously recorded material history at one donor. A donor
can stay compact until the whole observer horizon. Otherwise one fixed
outgoing section and its preceding compact history cover it. An initially
outgoing top has no preceding interval. -/
def ThroughHorizon (q L δ C K T : ℝ) (N m : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  CompactThrough q L C T (m+1) μ ∨
  ∃ (H ta sout S E rn ap Rp Cp Cg Tplus Clocal : ℝ) (u : ℝ → VortexState) (rot : Circle),
    let τ := tau q L (m+1)
    let te := time ta τ sout
    H ≤ 1 ∧ 0 ≤ ta ∧ 0 ≤ sout ∧ Rp ≤ 2 ∧ 0 ≤ Clocal ∧ Clocal ≤ C ∧
    te+τ*S ≤ H ∧ T ≤ te+τ*S ∧ (0 < te → CompactThrough q L C te (m+1) μ) ∧
    OutgoingStageData q L H te S rn ap Rp Cp Cg K E N (m+1) Ω μ u rot ∧
    FullAgeImpulseData H q L δ Tplus Clocal K ta sout S N m Ω μ

/-- Query the fixed history at every physical time up to the horizon.
The same outgoing section, orbit and rotation are used at all times. -/
theorem query {q L δ C K T t : ℝ} {N m : ℕ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    (h : ThroughHorizon q L δ C K T N m Ω μ) (ht : t ∈ Icc (0:ℝ) T) :
    CompactThrough q L C t (m+1) μ ∨ OutgoingAt q L δ C K t N m Ω μ := by
  rcases h with hc | ⟨H,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,u,rot,hH,hta,hsout,hR,hc₀,hC,hEnd,hCover,hPre,hOut,hFull⟩
  · exact Or.inl (shorter hc ht.2)
  let τ := tau q L (m+1)
  let te := time ta τ sout
  have hτ : 0 < τ := tau_pos q L _
  by_cases hlt : t < te
  · exact Or.inl (shorter (hPre (ht.1.trans_lt hlt)) hlt.le)
  let v := (t-te)/τ
  have hv : v ∈ Icc (0:ℝ) S := ⟨div_nonneg (sub_nonneg.mpr (le_of_not_gt hlt)) hτ.le,
    (div_le_iff₀ hτ).mpr (by change T ≤ te+τ*S at hCover; linarith only [ht.2,hCover])⟩
  have hTime : time te τ v=t := by dsimp only [time,v]; field_simp [hτ.ne']; ring
  exact Or.inr ⟨H,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,v,u,rot,hH,hta,hsout,hR,hc₀,hC,hEnd,hv,hTime,hOut,hFull⟩

end EulerLean.Patch.PresectionDonorCoverage
