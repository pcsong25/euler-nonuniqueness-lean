import EulerLean.Patch.BootstrapArcCentroidJets

/-! On a section neighborhood fixed by the actual reference orbit, the
true normalized physical radius has derivative at least one quarter of
the isolated crossing rate, on every available native arc prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcRadiusRate
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open SourceSectionRadius BootstrapArcCentroidJets
open scoped Topology

private theorem section_tube {C : Constants} {r : Reference} (hv : r.valid C) :
    ∃ w > (0:ℝ), w < r.Ta ∧ r.Ta+w < C.Tplus ∧ ∃ ξ > (0:ℝ), ∃ M ≥ (1:ℝ),
      ∀ (Q : Circle) (s : ℝ), |s-r.Ta| ≤ w → ∀ y : Configuration,
        ‖y-RotationNormalization.rotateConfiguration Q (r.config s)‖ < ξ →
        y ∈ ConfigurationField.collisionFree ∧ ‖fderiv ℝ radius y‖ ≤ M ∧ r.gstar/2 ≤ rate y := by
  have hc := (BootstrapArcDeadline.reference_window hv).1
  obtain ⟨hpos,hext,hTa,hTp,_,_,hRef,hR,_,_,_,_,hTube,_⟩ := hv
  have hδ := hpos.2.2.2.2.2.1
  let K := SourceArcSetGeometry.arcSet C.Tplus r.config
  have hK : IsCompact K := SourceSectionRateTube.compact_arc hc
  have hKF : K ⊆ ConfigurationField.collisionFree := by
    rintro y ⟨s,hs,θ,_,rfl⟩
    have hh := hRef.2.1 s ((neg_lt_zero.mpr hext).trans_le hs.1)
    exact (SourceArcCenteredReference.properties (Circle.exp θ) hh.2.1 hh.1).1
  obtain ⟨d,hd,hInside⟩ := hK.exists_cthickening_subset_open ConfigurationField.collisionFree_isOpen hKF
  have hKC : IsCompact (Metric.cthickening d K) := hK.cthickening
  have hSmooth : ContDiffOn ℝ (⊤:ℕ∞) radius ConfigurationField.collisionFree :=
    fun _ hy => (contDiffAt_radius hy).contDiffWithinAt
  have hD := hSmooth.continuousOn_fderiv_of_isOpen ConfigurationField.collisionFree_isOpen (by simp)
  obtain ⟨Md,hMd⟩ := hKC.exists_bound_of_continuousOn (hD.mono hInside)
  obtain ⟨σ,hσ,hRad⟩ := Metric.uniformContinuousOn_iff.mp
    (hKC.uniformContinuousOn_of_continuous continuous_radius.continuousOn) _ (half_pos hδ)
  obtain ⟨a,ha,hnear⟩ := Metric.continuousWithinAt_iff.mp
    ((continuous_radius.comp_continuousOn hc) r.Ta ⟨hTa.le,hTp.le⟩) _ (half_pos hδ)
  let w := min (r.Ta/2) (min ((C.Tplus-r.Ta)/2) (a/2))
  have hw : 0 < w := lt_min (half_pos hTa) (lt_min (half_pos (sub_pos.mpr hTp)) (half_pos ha))
  have hwT : w < r.Ta := (min_le_left _ _).trans_lt (half_lt_self hTa)
  have hwE : w ≤ (C.Tplus-r.Ta)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwA : w < a := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha)
  let ξ := min d (min σ C.δarc)
  refine ⟨w,hw,hwT,by linarith only [hwE,hTp],ξ,lt_min hd (lt_min hσ hδ),
    max 1 Md,le_max_left _ _,?_⟩
  intro Q s hs y hy
  have hsc : s ∈ Icc (0:ℝ) C.Tplus := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    constructor <;> linarith only [h₁,h₂,hwT,hwE,hTp]
  obtain ⟨θ,hθ,hQ⟩ := BootstrapArcCoordinates.bounded_angle Q
  let z := RotationNormalization.rotateConfiguration Q (r.config s)
  have hz : z ∈ K := ⟨s,hsc,θ,hθ,by rw [hQ]⟩
  have hdist : dist y z < ξ := by simpa only [dist_eq_norm] using hy
  have hmem := Metric.mem_cthickening_of_dist_le y z d K hz (hdist.le.trans (min_le_left _ _))
  have hzmem := Metric.self_subset_cthickening (δ:=d) K hz
  have hyz := hRad _ hmem _ hzmem (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsr := hnear hsc (show dist s r.Ta < a by rw [Real.dist_eq]; exact hs.trans_lt hwA)
  simp only [Real.dist_eq,Function.comp_apply,hR] at hsr
  change dist (radius y) (radius (RotationNormalization.rotateConfiguration Q (r.config s))) < _ at hyz
  rw [Real.dist_eq,radius_rotation] at hyz
  have hδy : |radius y-C.Rout| ≤ C.δarc := by
    have htri := abs_sub_le (radius y) (radius (r.config s)) C.Rout
    linarith only [htri,hyz,hsr]
  have hInf : Metric.infDist y K ≤ 2*C.δarc := by
    have h₁ := (Metric.infDist_le_dist_of_mem hz).trans hdist.le
    have h₂ : ξ ≤ C.δarc := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h₁,h₂,hδ]
  exact ⟨hInside hmem,(hMd y hmem).trans (le_max_right _ _),(hTube y hInf).2.2 hδy⟩

theorem exists_band {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (ha : C.δarc ≤ 1/128) (hk : 4 ≤ C.c₀*C.Kout) :
    ∃ w > (0:ℝ), w < r.Ta ∧ r.Ta+w < C.Tplus ∧
      ∀ᶠ L : ℝ in atTop, ∀ {H ts S : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
        Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
        S ∈ Icc 0 C.Tplus → ts+tau q L n*S ≤ H → ∀ s ∈ Ioo (0:ℝ) S, |s-r.Ta| ≤ w →
        ∃ g ≥ r.gstar/4, HasDerivAt (fun u => radius (state h n ts u)) g s := by
  obtain ⟨w,hw,hwT,hwE,ξ,hξ,M,hM,hgeo⟩ := section_tube hv
  have hTp := (hv.2.2.1.trans hv.2.2.2.1).le
  obtain ⟨_,_,_,_,_,_,_,hpre⟩ := BootstrapArcMaterial.exists_prefix_bounds (Crot:=C.Crot) h3 hTp
    hv.1.2.2.2.2.1 hv.1.1 hv.1.2.1.le r hv.2.1 hv.2.2.2.2.2.2.1
  have hm := zero_lt_one.trans_le hM
  have hgpos := hv.2.2.2.2.2.1
  have htol : 0 < (r.gstar/4)/M := by positivity
  refine ⟨w,hw,hwT,hwE,?_⟩
  filter_upwards [hpre C B rfl rfl rfl hU hδ ha hk ξ hξ,eventually_jet h3 hv B hU hδ ha hk htol]
    with L hP hJ
  intro H ts S N n hq h hg hn hit hS hend s hs hband
  obtain ⟨E,hjet,hErr⟩ := hJ hg hn hit hS hend s hs
  have hp := hP hg hn hit hS.1 hS.2 hend _ hg.2.2.choose_spec.1
  let Y := state h n ts
  obtain ⟨hfree,hDiff,hRate⟩ := hgeo _ s hband (Y s)
    (hp.2.2.2.2 s (Ioo_subset_Icc_self hs)).2.2.1
  have he : ‖(fderiv ℝ radius (Y s)) E‖ ≤ r.gstar/4 := calc
    _ ≤ ‖fderiv ℝ radius (Y s)‖*‖E‖ := (fderiv ℝ radius (Y s)).le_opNorm _
    _ ≤ M*‖E‖ := mul_le_mul_of_nonneg_right hDiff (norm_nonneg _)
    _ ≤ r.gstar/4 := by rw [mul_comm]; exact ((lt_div_iff₀ hm).mp hErr).le
  rw [Real.norm_eq_abs] at he
  refine ⟨rate (Y s)+(fderiv ℝ radius (Y s)) E,by linarith only [hRate,(abs_le.mp he).1],?_⟩
  have hd := (contDiffAt_radius hfree).differentiableAt (by simp)
  simpa only [Y,Function.comp_def,map_add,rate] using hd.hasFDerivAt.comp_hasDerivAt s hjet

end EulerLean.Patch.BootstrapArcRadiusRate
