import EulerLean.Patch.BootstrapNativePairMatching
import EulerLean.Patch.BootstrapNormalizedSourceData
import EulerLean.Patch.BootstrapOutgoingPairComparison
import Batteries.Tactic.OpenPrivate

/-! The actual native raw-pair application keeps the existing ordered
witness, the same isolated orbit, measured section and original history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePairConcentration
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic TransportMoment
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open BootstrapOutgoingPairReference BootstrapArcMaterial BootstrapStaticCompatibility
open scoped ENNReal Topology
open private eventually_margins from EulerLean.Patch.BootstrapOutgoingPairComparison

def Output {q L:ℝ} {N:ℕ} {hq:1<q} (C:Constants) (h:Pair q L N hq) (r:Reference)
    (n:ℕ) (tout T S Rpair Cgrow E:ℝ) (Q:Circle) : Prop :=
  MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tout S (1/128) (1/2)
    Rpair C.Cpair Cgrow C.Kout E N n (h.evolution 1).vorticity (canonicalTags h 1)
    (normalizedShift r) (Q*r.baseDirection) ∧
  ∀σ∈Icc (0:ℝ) S,∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n)
    ((tout+tau q L n*σ)/tau q L n) (canonicalTags h 1 n i (tout+tau q L n*σ))≤C.Cpair

/-- Every raw transport, full-past geometry and inherited entry hypothesis
is discharged from the SAME native regime and its strict arc output.
Only the already-proved static raw factory is consumed. -/
theorem on_regime {q L H T tout S Rpair Cgrow E target:ℝ} {N n:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (hArc:ArcOutput C r h H) (hCarc:1≤C.Carc)
    (hcs:C.cstar=1/8) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:16≤C.Kout)
    (hL:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L)
    (hSmall:136*Scales.h L^beta q<C.δloc) (hMargin:2*d q L n≤C.δloc*R L n)
    (hn:n≤N) (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tout)
    (hS:0<S) (hEnd:tout+tau q L n*S≤T) (hTH:T≤H) (hη:eta q L n≤1)
    (hEtaE:(eta q L n)^2≤E) (hETarget:E≤target)
    (hFactory:BootstrapOrderedPairParameters.PairAt q L C.ε₀ C.Kout
      (entryAllowance (2*C.Carc)) Rpair C.Cpair Cgrow target)
    (Q:Circle) (hErr:BootstrapNativePairMatching.Errors h r n tout T Q E) :
    Output C h r n tout T S Rpair Cgrow E Q := by
  have hd:=d_pos q L n
  have hτ:=tau_pos q L n
  have hEntry:=BootstrapNativePairEntry.at_outgoing hg hArc hCarc hn hη hout
  have hT:0<T:=(add_pos_of_nonneg_of_pos hEntry.1.1 (mul_pos hτ hS)).trans_le hEnd
  have hf:=BootstrapNativePairHistory.transport hg hT.le hTH
  have hgeo:=BootstrapNativePairHistory.geometry hg hcs ha hk hT hTH
  let μ:=canonicalTags h 1
  let μ₀:=initial h 1
  have hpt (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 4) (hij:i≠j) :
      d q L n/8≤‖centroid (μ n i) t-centroid (μ n j) t‖:=by
    simpa only [one_div,inv_mul_eq_div] using (hgeo t ht n hn).2.1 i j hij
  have hc (t:ℝ) (ht:t∈Icc (0:ℝ) T) := hgeo t ht n hn
  have hne02 (i j:Fin 4) (hi:i∈({0,2}:Finset (Fin 4))) (hj:j∈({1,3}:Finset (Fin 4))) :i≠j:=by
    intro he
    have hh:Disjoint ({0,2}:Finset (Fin 4)) {1,3}:=by decide
    exact Finset.disjoint_left.mp hh hi (he.symm ▸ hj)
  have hne13 (i j:Fin 4) (hi:i∈({1,3}:Finset (Fin 4))) (hj:j∈({0,2}:Finset (Fin 4))) :i≠j:=
    (hne02 j i hj hi).symm
  have hrmax:3*(d q L n*(1/128:ℝ))≤C.δloc*R L n:=by linarith only [hMargin,hd]
  have hsep:3*(d q L n*(1/128:ℝ))+3*d q L n/128<d q L n/8:=by linarith only [hd]
  have hdisk (i:Fin 4):μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (a q L n) (x-h.initialCenters 1 n i):=by
    apply Eventually.of_forall
    intro x
    rfl
  have hOrbit:=normalized_shift hg.2.1 hK
  obtain ⟨C0,_,hFull⟩:=BootstrapNormalizedSourceData.exists_bound hK hOrbit
  have hRaw:=hFactory hT (hTH.trans hg.2.2.choose_spec.2.1.1.2) hL hscale
    hg.2.1.1.1 hg.2.1.1.2.1.le hSmall hsep hn hrmax
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    μ μ₀ (fun k _ i=>(hf.2.2 k i).1)
    (Eventually.of_forall (fun x=>congrFun (initial_partition h 1) x))
    (fun k _ i=>(disk_properties h 1 k i).1 1) (fun k _ i=>(disk_properties h 1 k i).1 ⊤)
    (fun k _ i=>Eventually.of_forall (disk_properties h 1 k i).2.1)
    (fun k _ i=>(disk_properties h 1 k i).2.2.1) (fun k _ i=>(disk_properties h 1 k i).2.2.2)
    (fun k _ i=>(hf.2.2 k i).2) (fun t ht k hk i=>(hgeo t ht k hk).1 i)
    (fun t ht=>⟨by linarith only [hpt t (Ioo_subset_Icc_self ht) 0 2 (by decide),hd],
      by linarith only [hpt t (Ioo_subset_Icc_self ht) 1 3 (by decide),hd]⟩)
    (fun t ht i hi j hj=>(hc t (Ioo_subset_Icc_self ht)).2.2.2.1 i j (hne02 i j hi hj))
    (fun t ht i hi j hj=>(hc t (Ioo_subset_Icc_self ht)).2.2.2.1 i j (hne13 i j hi hj))
    (fun t ht k hk i=>(hgeo t (Ioo_subset_Icc_self ht) k
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)))).2.2.2.2 i)
    (fun t ht i=>(hc t ht).2.2.1 i)
    (fun t ht i hi j hj=>hpt t ht i j (hne02 i j hi hj))
    tout hEntry.1.1 hS hEnd (by positivity) (by positivity)
    (fun t ht=>hpt t ht 0 2 (by decide)) (fun t ht=>hpt t ht 1 3 (by decide))
    hMargin (h.initialCenters 1 n) hdisk hEntry.2.1 hEntry.2.2.1 hEntry.2.2.2
    (neg_lt_zero.mpr hg.2.1.2.2.1) (normalizedShift r) hFull (Q*r.baseDirection) E hEtaE hETarget
  dsimp only at hRaw
  have he:=hErr
  dsimp only [BootstrapNativePairMatching.Errors] at he
  have hh:=hRaw (by simpa only [SourceNormalizationJetsC1.time,mul_zero,add_zero] using he.1)
    (by simpa only [SourceNormalizationJetsC1.time,mul_zero,add_zero] using he.2)
  exact ⟨hh.1,hh.2.1⟩

/-- All smallness and matching guards are paid once before every cutoff.
The supplied PairAt is exactly the OUTPUT of the old ordered selector,
not an assumed concentration estimate. Its C0 is universally quantified. -/
theorem eventually_on_regime {q E:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hCarc:1≤C.Carc) (hcs:C.cstar=1/8)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) (hK:16≤C.Kout) (hE:0<E) :
    ∀ᶠ L:ℝ in atTop,∀{H T tout S Rpair Cgrow target:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq},
      Regime C B r h H → ArcOutput C r h H → n≤N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      0<S → tout+tau q L n*S≤T → T≤H → E≤target →
      BootstrapOrderedPairParameters.PairAt q L C.ε₀ C.Kout (entryAllowance (2*C.Carc))
        Rpair C.Cpair Cgrow target →
      ∀turn:ℕ→Circle,Matched C r h H turn → Output C h r n tout T S Rpair Cgrow E (turn n) := by
  filter_upwards [eventually_margins h3 hv.1.1,
    SourceEtaSmall.eventually_all_small h3 (Real.sqrt_pos.mpr hE),
    BootstrapNativePairMatching.eventually_errors h3 hv B hU hδ ha hk hE] with L hnum hη hmatch
  intro H T tout S Rpair Cgrow target N n hq h hg hArc hn hout hS hEnd hTH hET hPair turn hm
  have htout:0≤tout:=(BootstrapPairImpulseGeometry.entry_offset hg hn hout).1.1
  have hT:0<T:=(add_pos_of_nonneg_of_pos htout (mul_pos (tau_pos q L n) hS)).trans_le hEnd
  have hTout:tout≤T:=(le_add_of_nonneg_right (mul_nonneg (tau_pos q L n).le hS.le)).trans hEnd
  have hsq:(eta q L n)^2≤E:=by
    have hh:=pow_le_pow_left₀ (eta_pos q L n).le (hη.2 n).2.1.le 2
    simpa only [Real.sq_sqrt hE.le] using hh
  exact on_regime hg hArc hCarc hcs ha hk hK hnum.1 hnum.2.1 hnum.2.2.1 (hnum.2.2.2 n)
    hn hout hS hEnd hTH (hη.2 n).2.2.le hsq hET hPair (turn n)
    (hmatch hg hn hout hT hTH hTout turn hm)

/-- The genuine pair support is strictly inside its ORIGINAL entry-defined
receiving core, including both closed endpoints. No radius is replaced. -/
theorem strict_core {q L H T tout S Rpair Cgrow E:ℝ} {N n:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (ha:C.δarc≤1/128) (hn:n≤N)
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tout)
    (hR:Rpair<3*(1/128:ℝ)/4) (hTH:T≤H) (hEnd:tout+tau q L n*S≤T)
    (Q:Circle) (hOut:Output C h r n tout T S Rpair Cgrow E Q) :
    ∀σ∈Icc (0:ℝ) S,∀i:Fin 4,
      SourceEssentialSupport.essentialSupport (tags h 1 n i (tout+tau q L n*σ))⊆
        Metric.ball (center (tags h 1 n i (tout+tau q L n*σ))) (pairRadius h n tout*d q L n) := by
  have hreg:=hg
  obtain ⟨_,hv,turn,hm,hGeom,_⟩:=hreg
  have hentry:=(Lemma42Definition41.entry hg.1 hv ha hm hGeom).2 n hn tout hout
  have hd:=d_pos q L n
  have hmin:15*d q L n/16≤min ‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n tout)‖
      ‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n tout)‖:=le_min hentry.1.1 hentry.2.1
  have hrlo:(15/1024:ℝ)≤pairRadius h n tout:=by
    unfold pairRadius
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hmin]
  have hRsmall:Rpair/2<pairRadius h n tout:=by linarith only [hR,hrlo]
  obtain ⟨_,_,_,_,_,_,hAll,_⟩:=hOut.1
  intro σ hσ i
  have he:(tout+tau q L n*σ)∈Icc (0:ℝ) H:=
    ⟨add_nonneg (BootstrapPairImpulseGeometry.entry_offset hg hn hout).1.1
      (mul_nonneg (tau_pos q L n).le hσ.1),
      ((add_le_add (le_rfl : tout≤tout) (mul_le_mul_of_nonneg_left hσ.2 (tau_pos q L n).le)).trans hEnd).trans hTH⟩
  have ht1:(tout+tau q L n*σ)∈Icc (0:ℝ) 1:=⟨he.1,he.2.trans hGeom.1.2⟩
  have hp:=((on_unit h hg.1 1).2.2 n i)
  have h1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (on_unit h hg.1 1).1 hp.1
    ((disk_properties h 1 n i).1 1) _ ht1).1
  have hClosed:=SourceEssentialSupport.support_subset_closed h1.aestronglyMeasurable Metric.isClosed_closedBall
    (((hAll σ hσ).2 i).2.2.2.2.2.2)
  have hStrict:=hClosed.trans (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_left hRsmall hd))
  have heq:=hp.2.2 _ ht1
  have hCenter:center (canonicalTags h 1 n i (tout+tau q L n*σ))=
      center (tags h 1 n i (tout+tau q L n*σ)):=integral_congr_ae
    (heq.mono (fun x hx=>congrArg (fun a:ℝ=>a • x) hx))
  have hSupport:SourceEssentialSupport.essentialSupport (canonicalTags h 1 n i (tout+tau q L n*σ))=
      SourceEssentialSupport.essentialSupport (tags h 1 n i (tout+tau q L n*σ)):=
    congrArg Measure.support (withDensity_congr_ae (heq.mono (fun x hx=>congrArg ENNReal.ofReal hx)))
  change SourceEssentialSupport.essentialSupport (canonicalTags h 1 n i (tout+tau q L n*σ))⊆
    Metric.ball (center (canonicalTags h 1 n i (tout+tau q L n*σ)))
      (d q L n*pairRadius h n tout) at hStrict
  simpa only [hSupport,hCenter,mul_comm (d q L n)] using hStrict

/-- Singleton windows are handled by their actual entry data, without
asking a future provisional regime to exist. The honest allowance here is
Carc (and1 for the prepared finest disk), not an unproved Carc<=Cpair. -/
theorem at_entry {q L H tout:ℝ} {N n:ℕ} {hq:1<q}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}
    (hg:Regime C B r h H) (hArc:ArcOutput C r h H) (hCarc:1≤C.Carc)
    (hcs:C.cstar=1/8) (ha:C.δarc≤1/128) (hn:n≤N)
    (hout:outgoing q L N n H C.hStar C.Rout (tags h)=some tout) (hη:eta q L n<1/1024) :
    ∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (tout/tau q L n)
      (tags h 1 n i tout)≤C.Carc ∧
      SourceEssentialSupport.essentialSupport (tags h 1 n i tout)⊆
        Metric.ball (center (tags h 1 n i tout)) (pairRadius h n tout*d q L n) := by
  have hreg:=hg
  obtain ⟨_,hv,turn,hm,hGeom,_⟩:=hreg
  have hentry:=(Lemma42Definition41.entry hg.1 hv ha hm hGeom).2 n hn tout hout
  have hd:=d_pos q L n
  have hmin:15*d q L n/16≤min ‖GeneralPairs.d₁ (BootstrapFinitePair.centers h 1 n tout)‖
      ‖GeneralPairs.d₂ (BootstrapFinitePair.centers h 1 n tout)‖:=le_min hentry.1.1 hentry.2.1
  have hrlo:(15/1024:ℝ)≤pairRadius h n tout:=by
    unfold pairRadius
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hmin]
  intro i
  rcases lt_or_eq_of_le hn with hlt | rfl
  · have ht:=(BootstrapPairImpulseGeometry.entry_offset hg hn hout).1
    obtain ⟨_,_,_,_,hP,_,_⟩:=hArc tout ht n (BootstrapNativePairEntry.outgoing_arc hg hlt hout)
    refine ⟨(hP i).1,((hP i).2).trans (Metric.ball_subset_ball ?_)⟩
    rw [hcs]
    nlinarith only [mul_le_mul_of_nonneg_right hrlo hd.le,hd]
  · have hz:=(top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout)
      n (tags h) (t:=0) le_rfl).2.1
    have he:tout=0:=Option.some.inj (hout.symm.trans hz)
    subst tout
    refine ⟨?_,?_⟩
    · simpa only [zero_div] using (BootstrapInitialPatches.quantity h 1 n i (hη.le.trans (by norm_num))).trans hCarc
    · rw [BootstrapInitialPatches.support,show center (tags h 1 n i 0)=_ from
        congrFun (BootstrapInitialSections.centers_zero h 1 n) i]
      apply Metric.closedBall_subset_ball
      unfold a
      have hs:eta q L n<pairRadius h n 0:=hη.trans_le (by linarith only [hrlo])
      nlinarith only [mul_lt_mul_of_pos_left hs hd]

/-- The singleton entry result is uniform before all indices and cutoffs.
It combines with the positive-prefix theorem at the same chosen scale. -/
theorem eventually_entry {q:ℝ} (h3:3≤q) (C:Constants) (hCarc:1≤C.Carc)
    (hcs:C.cstar=1/8) (ha:C.δarc≤1/128) :
    ∀ᶠ L:ℝ in atTop,∀{H tout:ℝ}{N n:ℕ}{hq:1<q}{h:Pair q L N hq}
      {B:BootstrapRegimeComparison.Constants}{r:Reference},Regime C B r h H →
      ArcOutput C r h H → n≤N → outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      ∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (tout/tau q L n)
        (tags h 1 n i tout)≤C.Carc ∧
        SourceEssentialSupport.essentialSupport (tags h 1 n i tout)⊆
          Metric.ball (center (tags h 1 n i tout)) (pairRadius h n tout*d q L n) := by
  filter_upwards [SourceEtaSmall.eventually_all_small h3 (by norm_num:(0:ℝ)<1/1024)] with L hSmall
  intro H tout N n hq h B r hg hArc hn hout
  exact at_entry hg hArc hCarc hcs ha hn hout (hSmall.2 n).2.1

end EulerLean.Patch.BootstrapNativePairConcentration
