import EulerLean.Patch.Lemma57
import EulerLean.Patch.BootstrapArcMaterialScaling

/-! Actual centered entry coordinates and measured section radius for
the restarted arc of Lemma 5.8 (PDF pp. 60–61). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcCoordinates
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapFiniteMaterial
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1 BootstrapPositiveSection
open scoped Topology
variable {q L H : ℝ} {N : ℕ} {hq : 1 < q} {C : Constants}
variable {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}

theorem bounded_angle (Q : Circle) : ∃ θ ∈ Icc (0:ℝ) (2*Real.pi), Circle.exp θ = Q := by
  exact ⟨Circle.angleDiff 1 Q,⟨Circle.angleDiff_nonneg _ _,(Circle.angleDiff_lt_two_pi _ _).le⟩,
    by simpa only [mul_one] using (Circle.exp_angleDiff_mul (x:=(1:Circle)) (y:=Q))⟩

/-- The raw arc may use any real lift of the matched entry rotation. All
the other entries are the actual normalized physical observables. -/
theorem eventually_entry {q : ℝ} (h3 : 3 ≤ q) (C : Constants)
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q}
      {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq},
      Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
      ∀ turn : ℕ → Circle, Matched C r h H turn →
      let μ := tags h 1
      let ν := SourceNormalizationExteriorC1.components ts (tau q L n) (d q L n) (canonicalTags h 1 n)
      let y := fun i => ClusterCorrectedTransport.centers ν i 0
      let A := action q L n μ ts
      let U := unstable q L n μ ts
      let V := stable q L n μ ts
      let ξ := offset q L n μ ts
      (A,U,V) ∈ smallSaddleBox ∧ ‖ξ‖ ≤ 1/16 ∧
        max (max |A-1| (max |U-C.hStar| |V|)) ‖ξ‖ < ε ∧
        ∃ θ, turn n = Circle.exp θ ∧ (fun i => y i - SourceRigidResidual.mean y) =
          CenteredGeometry.configuration A U V θ ξ := by
  filter_upwards [eventually_error h3 C 1 hε] with L herr
  intro H ts N n hq B r h hg hn hit turn hm
  obtain ⟨_,ht,_,hs,_,_,_⟩ := donor hg hn hit
  have hts : ts ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hs.1,hs.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  obtain ⟨hbox,hξ,θ,hrot,hcfg⟩ := BootstrapCrossingState.entry_chart hU hδ hg hn hit turn hm
  have hw := pointwise hg hn hit ⟨hts.1,le_rfl⟩
  have hmax := max_le (max_le hw.1 (max_le (exit_unstable hg hn hit) hw.2.1)) hw.2.2.1
  refine ⟨hbox,hξ,hmax.trans_lt (herr n ts hts).2.1,θ,hrot,?_⟩
  have hy := BootstrapArcMaterial.normalized_centered h h3 1 n ts 0 (by simpa using hts)
  rw [mul_zero,add_zero] at hy
  exact hy.trans hcfg

theorem physical_centers {t : ℝ} (h : Pair q L N hq) (h3 : 3 ≤ q) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    (fun i => TransportMoment.centroid (canonicalTags h 1 n i) t) = centers h 1 n t := by
  have he (i : Fin 4) := ((on_unit h h3 1).2.2 n i).2.2 t ht
  exact funext fun i => integral_congr_ae ((he i).mono fun x hx => congrArg (fun w : ℝ => w • x) hx)

/-- At each original time the physical canonical radius is the rescaled
native monitor, even when the stored inverse flow is only specified a.e. -/
theorem radius {t : ℝ} (h : Pair q L N hq) (h3 : 3 ≤ q) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    SourceSectionRadius.radius (fun i => TransportMoment.centroid (canonicalTags h 1 n i) t) =
      (d q L n)^2 * shapeRadius q L n (tags h) t := by
  rw [physical_centers h h3 n ht,BootstrapFiniteSections.physical_radius h h3 n ht]

/-- A genuine first transverse crossing on the physical arc selects the
same native outgoing section, including when the common horizon is later. -/
theorem outgoing {ts tout tright : ℝ} {n : ℕ}
    (hg : Regime C B r h H) (hn : n < N) (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts)
    (hto : tout ∈ Icc ts H) (hr : tout ≤ tright)
    (hcross : SourceSectionRadius.radius (fun i => TransportMoment.centroid (canonicalTags h 1 n i) tout) =
      (d q L n)^2*C.Rout)
    (hfirst : ∀ t ∈ Icc ts tright,
      SourceSectionRadius.radius (fun i => TransportMoment.centroid (canonicalTags h 1 n i) t) =
        (d q L n)^2*C.Rout → t=tout) :
    BootstrapSectionTimes.outgoing q L N n H C.hStar C.Rout (tags h) = some tout := by
  obtain ⟨_,ht,_,hs,_,_,_⟩ := donor hg hn hit
  have hH := hg.2.2.choose_spec.2.1.1
  have hts := ht.1.trans hs.1
  have hd := (sq_pos_of_pos (d_pos q L n)).ne'
  apply (BootstrapFiniteSections.outgoing_iff h hg.1 hH hn hit).mpr
  rw [radius h hg.1 n ⟨hts.trans hto.1,hto.2.trans hH.2⟩] at hcross
  refine ⟨hto,mul_left_cancel₀ hd hcross,?_⟩
  intro t ht' he
  apply ht'.2.ne
  apply hfirst t ⟨ht'.1,ht'.2.le.trans hr⟩
  rw [radius h hg.1 n ⟨hts.trans ht'.1,ht'.2.le.trans (hto.2.trans hH.2)⟩,he]

end EulerLean.Patch.BootstrapArcCoordinates
