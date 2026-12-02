import EulerLean.Patch.BootstrapArcMaterialHistory
import EulerLean.Patch.BootstrapArcCoordinates
import EulerLean.Patch.SourceSeparatedBootstrap

/-! Incoming material on every available prefix after the actual positive
section (Proposition 4.4 and Lemma 5.8, printed pp. 34–35 and 59–61). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcMaterial
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapSectionTimes
open scoped ENNReal Topology

private theorem support_of_quantity {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hg : Regime C B r h H) {n : ℕ} (hn : n ≤ N) {t A ξ : ℝ} (ht : t ∈ Icc 0 H) (i : Fin 4)
    (hP : BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (canonicalTags h 1 n i t) ≤ A)
    (hsmall : A*SupportScale.polynomialRadius (eta q L n) (t/tau q L n) < ξ) :
    SourceEssentialSupport.essentialSupport (tags h 1 n i t) ⊆
      Metric.ball (center (tags h 1 n i t)) (d q L n*ξ) := by
  obtain ⟨hp,hpos,hmass,he⟩ := probability_at hg 1 ht n i
  have hS := congrArg Measure.support (withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx))
  have hc : center (canonicalTags h 1 n i t)=center (tags h 1 n i t) :=
    integral_congr_ae (he.mono fun x hx => congrArg (fun v : ℝ => v • x) hx)
  have hcomp := SourceEssentialSupport.isCompact_essentialSupport (hp 1).aestronglyMeasurable
    (isCompact_closedBall _ _) (BootstrapChartMaterial.macro_carrier hg 1 ht hn i)
  have hrad := ((BootstrapPatchQuantity.le_iff (d_pos q L n) (eta_pos q L n)
    (div_nonneg ht.1 (tau_pos q L n).le) hcomp
    (SourceEssentialSupport.nonempty_essentialSupport (hp 1) hpos hmass)).mp hP).2.2.2
  change SourceEssentialSupport.essentialSupport (canonicalTags h 1 n i t)=_ at hS
  rw [hS,hc,mul_left_comm A] at hrad
  exact hrad.trans (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_left hsmall (d_pos q L n)))

private theorem propagated {a ρ K s T ξ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hT : s ≤ T)
    (hentry : a*Real.exp (K*T) ≤ ξ/2) (hrem : (1+T)*ρ*Real.exp (K*T) < ξ/2) :
    (a+s*ρ)*Real.exp (K*s) < ξ := by
  have htime : s ≤ 1+T := by linarith only [hT]
  have hAdd : a+s*ρ ≤ a+(1+T)*ρ := add_le_add le_rfl (mul_le_mul_of_nonneg_right htime hρ)
  have hmul := mul_le_mul hAdd
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hK)) (Real.exp_pos _).le
    (add_nonneg ha (mul_nonneg (hs.trans htime) hρ))
  rw [add_mul] at hmul
  linarith only [hmul,hentry,hrem]

def PrefixBounds {q L : ℝ} {N : ℕ} {hq : 1 < q} (h : Pair q L N hq) (r : Reference)
    (Tplus c Cs A Cinit ξ : ℝ) (turn : Circle) (n : ℕ) (ts S : ℝ) : Prop :=
  let τ := tau q L n
  let dₙ := d q L n
  let η := eta q L n
  let ν := SourceNormalizationExteriorC1.components ts τ dₙ (canonicalTags h 1 n)
  let u := SourceNormalizationJetsC1.velocity ts τ dₙ (fun t => canonicalVelocity ((h.evolution 1).vorticity t))
  let V := ClusterVarianceDynamics.exteriorField strength ν u
  let rad := c/16
  let z := SourceArcCenteredReference.reference turn r.orbit
  let ρ := SourceArcErrorSmall.errorBound q L c Cs (8*(A+Cinit)) n
  Integrable (LiteralNormSourceSupport.budget rad strength ν V 0) ((volume : Measure ℝ).restrict (Icc 0 S)) ∧
    BddAbove (SourceRotationBudget.instantaneous rad ν V 0 '' Icc 0 S) ∧
    SourceRotationBudget.total S rad strength ν V 0 < HierarchySourceArcDefectC1.allowance c Cs Tplus ∧
    HierarchySourceArcConcentrationC1.Concentration η rad A (ts/τ) S ν u ∧
    ∀ s ∈ Icc (0:ℝ) S, let t := ts+τ*s
      let y := centered h 1 n t
      (∀ i, BootstrapPatchQuantity.quantity dₙ η (t/τ) (tags h 1 n i t) ≤ A ∧
        SourceEssentialSupport.essentialSupport (tags h 1 n i t) ⊆
          Metric.ball (center (tags h 1 n i t)) (dₙ*ξ)) ∧
        ‖y-z s‖ ≤ (‖centered h 1 n ts-z 0‖+s*ρ)*Real.exp ((3/c^2)*s) ∧
        ‖y-z s‖ < ξ ∧ Metric.infDist y (SourceArcSetGeometry.arcSet Tplus r.config) < ξ

/-- The incoming patch allowance precedes the choice of the native arc
allowance, accuracy, scale, cutoff and histories. The same fixed test
duration and three displayed scalar inputs give the same allowance. -/
theorem exists_prefix_bounds {q Tplus δloc cstar Crot hStar : ℝ} (h3 : 3 ≤ q)
    (hT : 0 ≤ Tplus) (hc : 0 < cstar) (hδ : 0 < δloc) (hδmax : δloc ≤ 1/64)
    (r : Reference) (hext : 0 < r.extension)
    (href : FixedPositiveReferenceArcHelper.IncomingReferenceData hStar r.extension r.orbit) :
    ∃ A ≥ (1:ℝ), ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∃ Cs ≥ (4:ℝ),
      ∀ (C : Constants) (B : BootstrapRegimeComparison.Constants),
        C.δloc=δloc → C.cstar=cstar → C.Crot=Crot →
        2*C.hStar ≤ 1/16 → C.δstar ≤ 1/16 → C.δarc ≤ 1/128 → 4 ≤ C.c₀*C.Kout →
        ∀ ξ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {H ts S : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
          Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h)=some ts →
          0 ≤ S → S ≤ Tplus → ts+tau q L n*S ≤ H →
          ∀ turn : ℕ → Circle, Matched C r h H turn →
            PrefixBounds h r Tplus c Cs A (entryAllowance (2*Crot)) ξ (turn n) n ts S := by
  let Cinit := entryAllowance (2*Crot)
  have hI : 1 ≤ Cinit := le_max_left _ _
  obtain ⟨δa,hδa,c,hc0,hc1,Cs,hCs,_,η₀,_,_,A,hA,Larc,_,hAll⟩ :=
    SourceSeparatedBootstrap.exists_arc_threshold h3 hT (neg_lt_zero.mpr hext) hI
      (div_pos hc (by norm_num : (0:ℝ)<2)) hδ hδmax r.orbit (fun t ht => (href.2.1 t ht).2.1)
      (fun t ht => (href.2.1 t ht).1)
  refine ⟨A,hA,c,hc0,hc1,Cs,hCs,?_⟩
  intro C B hloc hgap hrot hU hδstar hδarc hcone ξ hξ
  let E := Real.exp ((3/c^2)*Tplus)
  have hE : 0 < E := Real.exp_pos _
  have h1T : 0 < 1+Tplus := by linarith only [hT]
  have hEntryTol : 0 < min (δa/4) (ξ/2)/E := div_pos (lt_min (by positivity) (by positivity)) hE
  have hRemTol : 0 < ξ/2/((1+Tplus)*E) := by positivity
  have hA0 := zero_lt_one.trans_le hA
  obtain ⟨ηr,hηr,_,hsmallR⟩ := SupportScale.exists_threshold hA0.le hξ
  filter_upwards [eventually_ge_atTop Larc,
    Lemma57.crossing_converges h3 C B hU hδstar hEntryTol,
    SourceArcErrorSmall.eventually_all_small h3 hc0 (show 0≤Cs by linarith only [hCs])
      (show 0≤8*(A+Cinit) by linarith only [hA,hI]) hRemTol,
    SourceEtaSmall.eventually_all_small h3 hηr] with L hL hentry hrem hη
  intro H ts S N n hq h hg hn hit hS hST hend turn hm
  have hH := hg.2.2.choose_spec.2.1.1
  obtain ⟨ht,_,_,hInit⟩ := at_positive hg hn hit
  rw [hrot] at hInit
  obtain ⟨hZ,hcar,hcent,hgap'⟩ := history_on_prefix hg hδarc hcone 1 hn.le ht.1 hend
  rw [hloc] at hcar hcent
  rw [hgap] at hgap'
  have hf := on_unit h h3 1
  obtain ⟨_,_,_,_,_,_,hUse⟩ := hAll L hL
  have hRaw := hUse zero_lt_one le_rfl ht.1 hS hST hn.le (hend.trans hH.2)
    hf.1 hf.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    (canonicalTags h 1) (initial h 1) (fun k _ i => (hf.2.2 k i).1)
    (Eventually.of_forall (congrFun (initial_partition h 1)))
    (fun k _ i => (disk_properties h 1 k i).1 1) (fun k _ i => (disk_properties h 1 k i).1 ⊤)
    (fun k _ i => Eventually.of_forall (disk_properties h 1 k i).2.1)
    (fun k _ i => (disk_properties h 1 k i).2.2.1) (fun k _ i => (disk_properties h 1 k i).2.2.2)
    (fun k _ i => (hf.2.2 k i).2.1) (reference h 1) hZ.continuousOn hcar hcent
    (h.initialCenters 1 n) (disk_at_origin_of_time h 1 n) hInit.1 hInit.2.1 hInit.2.2 hgap'
  obtain ⟨θ,hθ,hrotθ⟩ := BootstrapArcCoordinates.bounded_angle (turn n)
  let z := SourceArcCenteredReference.reference (turn n) r.orbit
  have hInitErr : ‖centered h 1 n ts-z 0‖*E < min (δa/4) (ξ/2) :=
    (lt_div_iff₀ hE).mp ((hentry hg hn hit).2 turn hm)
  have ht1 : ts ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hH.2⟩
  have he0 := normalized_centered h h3 1 n ts 0 (by simpa only [mul_zero,add_zero] using ht1)
  rw [mul_zero,add_zero] at he0
  have hEntryRaw := hRaw θ hθ
  dsimp only at hEntryRaw
  rw [he0,hrotθ] at hEntryRaw
  obtain ⟨⟨hi,hbdd,hcost,hcon,_,_,_,hgr⟩,hP⟩ := hEntryRaw (hInitErr.le.trans (min_le_left _ _))
  refine ⟨hi,hbdd,hcost,hcon,fun s hs => ?_⟩
  let t := ts+tau q L n*s
  have hτ := tau_pos q L n
  have htime : t ∈ Icc (0:ℝ) H := ⟨add_nonneg ht.1 (mul_nonneg hτ.le hs.1),
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hend⟩
  have htunit : t ∈ Icc (0:ℝ) 1 := ⟨htime.1,htime.2.trans hH.2⟩
  have hy := normalized_centered h h3 1 n ts s htunit
  have hgr' := hgr θ hθ s hs
  rw [hy,hrotθ] at hgr'
  let ρ := SourceArcErrorSmall.errorBound q L c Cs (8*(A+Cinit)) n
  have hρ : 0 ≤ ρ := by
    dsimp only [ρ,SourceArcErrorSmall.errorBound]
    positivity [h_pos L,tau_pos q L n,zero_lt_one.trans_le hI]
  have hsρ := (lt_div_iff₀ (mul_pos h1T hE)).mp (hrem.2 n)
  change ρ*((1+Tplus)*E) < ξ/2 at hsρ
  have hevol := propagated (norm_nonneg (centered h 1 n ts-z 0)) hρ
    (show (0:ℝ) ≤ 3/c^2 by positivity) hs.1 (hs.2.trans hST)
    (hInitErr.le.trans (min_le_right _ _)) (by
      change (1+Tplus)*ρ*E < ξ/2
      rwa [mul_assoc,mul_left_comm])
  refine ⟨fun i => ?_,hgr'.1,hgr'.1.trans_lt hevol,hgr'.2.trans_lt hevol⟩
  have hp := hP s hs i
  have he := (hf.2.2 n i).2.2 t htunit
  have hclock := (hg.2.2.choose_spec.2.1.2.2 1 n hn.le t htime).1
  exact ⟨(quantity_congr he (d_pos q L n) _ _).ge.trans hp,
    support_of_quantity hg hn.le htime i hp (hsmallR _ (eta_pos q L n) (hη.2 n).2.1 _
      (div_nonneg htime.1 hτ.le) hclock)⟩

end EulerLean.Patch.BootstrapArcMaterial
