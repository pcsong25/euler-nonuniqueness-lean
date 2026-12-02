import EulerLean.Patch.BootstrapOrderedPairParameters
import EulerLean.Patch.BootstrapDonorSections
import EulerLean.Patch.BootstrapOutgoingPairReference

/-! Original-age inherited entry bounds at a native measured outgoing section.
The physical moment calculation is retained from the existing private
compact-entry proof; no parent declarations or identities are changed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePairEntry
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapArcMaterial BootstrapStaticCompatibility
open scoped ENNReal Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1<q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem entry_of_quantity (hg : Regime C B r h H) (mode : Fin 2) {n : ℕ} (hn : n ≤ N)
    {t M : ℝ} (ht : t ∈ Icc 0 H) (hM : 0 ≤ M)
    (hP : ∀ i, BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t) ≤ M) :
    EntryBounds q L n t (entryAllowance M) (canonicalTags h mode n) := by
  have hd := d_pos q L n
  have hη := eta_pos q L n
  have hage := div_nonneg ht.1 (tau_pos q L n).le
  have hA : M ≤ entryAllowance M := (show M ≤ 2*M by linarith).trans (le_max_right _ _)
  have hEach (i : Fin 4) := by
    obtain ⟨hp,hpos,hmass,he⟩ := probability_at hg mode ht n i
    have hc := SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable
      (isCompact_closedBall _ _) (BootstrapChartMaterial.macro_carrier hg mode ht hn i)
    have hnz := SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass
    have hP' := (quantity_congr he hd _ _).trans_le (hP i)
    exact (BootstrapPatchQuantity.le_iff hd hη hage hc hnz).mp hP'
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have hI := (hEach i).1
    have hD := (hEach i).2.1
    rw [(scaling hg mode ht hn i).2.2.2.1] at hD
    calc
      _ ≤ M*(d q L n*eta q L n)^2+(d q L n)^2*(M*(eta q L n)^2) :=
        add_le_add hI (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
      _ = (2*M)*(a q L n)^2 := by unfold a; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · simpa only [mul_assoc] using (hEach i).2.2.1.trans (mul_le_mul_of_nonneg_right hA
      (mul_nonneg (pow_pos hd 24).le (by positivity)))
  · obtain ⟨hp,hpos,_,_⟩ := probability_at hg mode ht n i
    have hRadius : 0 ≤ SupportScale.polynomialRadius (eta q L n) (t/tau q L n) := by
      unfold SupportScale.polynomialRadius
      positivity
    have hrad := mul_le_mul_of_nonneg_right hA (mul_nonneg hd.le hRadius)
    rw [mul_left_comm (entryAllowance M)] at hrad
    filter_upwards [SourceEssentialSupport.ae_zero_outside (hp 1).aestronglyMeasurable hpos]
      with x hx hout
    exact hx fun hmem => hout (Metric.closedBall_subset_closedBall hrad ((hEach i).2.2.2 hmem))

/-- The ordinary outgoing endpoint is also on its own closed arc. -/
theorem outgoing_arc (hg : Regime C B r h H) {n : ℕ} (hn : n<N) {tout : ℝ}
    (hout : outgoing q L N n H C.hStar C.Rout (tags h)=some tout) :
    inStage q L N n H C.hStar C.Rout (tags h) 1 .arc tout := by
  obtain ⟨ts,hts,hpos,_,_,_⟩ := BootstrapDonorSections.predecessor hg hn hout
  exact ⟨rfl,hn,⟨ts,hts.2,hpos⟩,fun u hu => (Option.some.inj (hout.symm.trans hu)).le⟩

/-- The same strict compact output initializes BOTH outgoing pairs at the
measured physical time, including the genuinely prepared top at zero. -/
theorem at_outgoing (hg : Regime C B r h H) (hArc : ArcOutput C r h H)
    (hCarc : 1≤C.Carc) {n : ℕ} (hn : n≤N) (hη : eta q L n≤1) {tout : ℝ}
    (hout : outgoing q L N n H C.hStar C.Rout (tags h)=some tout) :
    tout ∈ Icc (0:ℝ) H ∧
      EntryBounds q L n tout (entryAllowance (2*C.Carc)) (canonicalTags h 1 n) := by
  have ht := (BootstrapPairImpulseGeometry.entry_offset hg hn hout).1
  refine ⟨ht,entry_of_quantity hg 1 hn ht (by linarith only [hCarc]) ?_⟩
  intro i
  rcases lt_or_eq_of_le hn with hlt | rfl
  · obtain ⟨ts,_,_,_,hP,_,_⟩ := hArc tout ht n (outgoing_arc hg hlt hout)
    exact (hP i).1.trans (by linarith only [hCarc])
  · have hz := (top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      n (tags h) (t:=0) le_rfl).2.1
    have he := Option.some.inj (hout.symm.trans hz)
    rw [he,zero_div]
    exact (BootstrapInitialPatches.quantity h 1 n i hη).trans (by linarith only [hCarc])

end EulerLean.Patch.BootstrapNativePairEntry
