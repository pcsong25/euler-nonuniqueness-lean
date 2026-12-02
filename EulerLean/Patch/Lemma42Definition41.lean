import EulerLean.Patch.Lemma42FinitePair
import EulerLean.Patch.Definition41
import EulerLean.Patch.BootstrapFiniteSections
import EulerLean.Scales.ConcentricMarginParameters

/-! Lemma 4.2 on the literal common bootstrap regime. The lengths of the
two entry dipoles come from the same positive reference arc, up to a
common rotation on each actual configuration. A receiver's first outgoing
hit is also an arc time. The prescribed finest pair starts directly at zero. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Lemma42Definition41
open Set MeasureTheory Euler Vortex ConfigurationField GeneralPairs
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41 OriginalFiniteFamilyData

private theorem reference_lengths {C : Constants} {r : Reference} (hv : r.valid C)
    (s : ℝ) (hs : 0 ≤ s) (u : Circle) :
    let y := RotationNormalization.rotateConfiguration u (r.config s)
    (1 ≤ ‖d₁ y‖ ∧ ‖d₁ y‖ ≤ 23/16) ∧ (1 ≤ ‖d₂ y‖ ∧ ‖d₂ y‖ ≤ 23/16) := by
  have hstate := hv.2.2.2.2.2.2.1.2.1 s (show s ∈ Ioi (-r.extension) from (neg_lt_zero.mpr hv.2.1).trans_le hs)
  let z := (r.orbit s).1
  let w := (r.orbit s).2
  let R := Intrinsic.R z w
  have hf := hstate.1
  have hR : 1<R := hstate.2.2.2.2.2.1
  have he := (Outgoing.pair_geometry hf.1 hf.2.1 hstate.2.2.1 hstate.2.2.2.1 hstate.2.2.2.2.2.2.1).1
  have hup : Real.sqrt (1+R^2) ≤ R+1 := (Real.sqrt_le_iff).mpr ⟨by linarith only [hR],by nlinarith only [hR]⟩
  have hlen : 1 ≤ ‖z-w‖ ∧ ‖z-w‖ ≤ 23/16 := by
    change ‖z-w‖^2 = Real.sqrt (1+R^2)-R+1 at he
    have hlo := Outgoing.one_le_difference_distance_function R
    constructor <;> nlinarith only [norm_nonneg (z-w),he,hlo,hup]
  have h₁ : d₁ (RotationNormalization.rotateConfiguration u (r.config s)) = rotation u (z-w) := by
    change rotation u (r.config s 0)-rotation u (r.config s 2)=_
    rw [←map_sub]
    simp [Reference.config,z,w]
  have h₂ : d₂ (RotationNormalization.rotateConfiguration u (r.config s)) = rotation u (-(z-w)) := by
    change rotation u (r.config s 1)-rotation u (r.config s 3)=_
    rw [←map_sub]
    simp only [Reference.config,centralState_one,centralState_three,z,w]
    congr 1
    abel
  simp only [h₁,h₂,LinearIsometryEquiv.norm_map,norm_neg,and_self]
  exact hlen

private theorem tube_lengths {C : Constants} {r : Reference} (hv : r.valid C) (hδ : C.δarc ≤ 1/128)
    {y : Configuration} (hy : Metric.infDist y (SourceArcSetGeometry.arcSet C.Tplus r.config) ≤ 2*C.δarc) :
    (15/16 ≤ ‖d₁ y‖ ∧ ‖d₁ y‖ ≤ 3/2) ∧ (15/16 ≤ ‖d₂ y‖ ∧ ‖d₂ y‖ ≤ 3/2) := by
  have hT : 0 ≤ C.Tplus := (hv.2.2.1.trans hv.2.2.2.1).le
  have hnear : Metric.infDist y (SourceArcSetGeometry.arcSet C.Tplus r.config) < 1/32 := by linarith only [hδ,hy]
  obtain ⟨z,⟨t,ht,θ,_,hz⟩,hdist⟩ := (Metric.infDist_lt_iff (SourceArcSetGeometry.arcSet_nonempty hT r.config)).mp hnear
  have hnorm : ‖y-z‖ < 1/32 := by rwa [dist_eq_norm] at hdist
  have hdist' (i : Fin 4) : ‖y i-z i‖ < 1/32 := (norm_le_pi_norm (y-z) i).trans_lt hnorm
  have hrel (i j : Fin 4) (h : 1 ≤ ‖z i-z j‖ ∧ ‖z i-z j‖ ≤ 23/16) :
      15/16 ≤ ‖y i-y j‖ ∧ ‖y i-y j‖ ≤ 3/2 := by
    have hv' : ‖(y i-y j)-(z i-z j)‖ ≤ ‖y i-z i‖+‖y j-z j‖ := by
      rw [sub_sub_sub_comm]
      exact norm_sub_le _ _
    have h₁ := norm_sub_norm_le (y i-y j) (z i-z j)
    have h₂ := norm_sub_norm_le (z i-z j) (y i-y j)
    rw [norm_sub_rev (z i-z j) (y i-y j)] at h₂
    constructor <;> linarith only [h.1,h.2,h₁,h₂,hv',hdist' i,hdist' j]
  have he := reference_lengths hv t ht.1 (Circle.exp θ)
  rw [←hz] at he
  exact ⟨hrel 0 2 he.1,hrel 1 3 he.2⟩

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

private theorem scale_lengths (h : Pair q L N hq) (n : ℕ) (t : ℝ)
    (hy : (15/16 ≤ ‖d₁ (centered h 1 n t)‖ ∧ ‖d₁ (centered h 1 n t)‖ ≤ 3/2) ∧
      (15/16 ≤ ‖d₂ (centered h 1 n t)‖ ∧ ‖d₂ (centered h 1 n t)‖ ≤ 3/2)) :
    let d := Scales.d q L n
    let b := BootstrapFinitePair.centers h 1 n t
    (15*d/16 ≤ ‖d₁ b‖ ∧ ‖d₁ b‖ ≤ 3*d/2) ∧ (15*d/16 ≤ ‖d₂ b‖ ∧ ‖d₂ b‖ ≤ 3*d/2) := by
  let d := Scales.d q L n
  let b := BootstrapFinitePair.centers h 1 n t
  let z := Vortex.centroid (b 0) (b 1) (b 2) (b 3)
  have hd : 0 < d := Scales.d_pos q L n
  have hr (i j : Fin 4) (hij : 15/16 ≤ ‖centered h 1 n t i-centered h 1 n t j‖ ∧
      ‖centered h 1 n t i-centered h 1 n t j‖ ≤ 3/2) :
      15*d/16 ≤ ‖b i-b j‖ ∧ ‖b i-b j‖ ≤ 3*d/2 := by
    have he : d • (centered h 1 n t i-centered h 1 n t j) = b i-b j := by
      change d • (d⁻¹ • (b i-z)-d⁻¹ • (b j-z)) = b i-b j
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hd.ne',one_smul,one_smul]
      abel
    rw [←he,norm_smul,Real.norm_of_nonneg hd.le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hij.1 hd.le,mul_le_mul_of_nonneg_left hij.2 hd.le]
  exact ⟨hr 0 2 hy.1,hr 1 3 hy.2⟩

/-- Both entry lengths are derived from the actual stage data, including the
top level for which there is no predecessor chart or arc. -/
theorem entry {C : Constants} {r : Reference} {h : Pair q L N hq} {H : ℝ} {turn : ℕ → Circle}
    (h3 : 3≤q) (hv : r.valid C) (hδ : C.δarc ≤ 1/128) (hm : Matched C r h H turn)
    (hg : Geometry C h H r.orbit (fun n => turn n*r.baseDirection)) : Lemma42StageGeometry.Entry C h H := by
  have hrot := reference_lengths hv r.Ta hv.2.2.1.le 1
  have h1 : ‖d₁ (r.config r.Ta)‖ ≤ 23/16 := by
    simpa [RotationNormalization.rotateConfiguration,GeneralPairs.d₁] using hrot.1.2
  have heps : C.ε₀ < min ‖d₁ (r.config r.Ta)‖ ‖d₂ (r.config r.Ta)‖/8 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩ := hv
    exact hp.2.2.2.2.2.2
  refine ⟨by linarith only [heps,(min_le_left _ ‖d₂ (r.config r.Ta)‖).trans h1],?_⟩
  intro n hn s hout
  apply scale_lengths
  rcases lt_or_eq_of_le hn with hlt | rfl
  · have ho := (ordinary_sections (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hlt (tags h)).2
    cases hp : positive q L N n H C.hStar C.Rout (tags h) with
    | none => simp [ho,hp] at hout
    | some te =>
      have hte := (BootstrapFiniteSections.outgoing_iff h h3 hg.1 hlt hp).mp hout
      have htime := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hg.1.1 (tags h) (N-n)).2 s
        (by simpa only [outgoing,if_pos hn] using hout)
      have harc : inStage q L N n H C.hStar C.Rout (tags h) 1 .arc s :=
        ⟨rfl,hlt,⟨te,hte.1.1,hp⟩,fun v hv => (Option.some.inj (hout.symm.trans hv)).le⟩
      exact tube_lengths hv hδ ((hg.2.2 1 n hn s htime).2.2.2.2.2.1 harc te hp).1
  · have hzero := (top_pair (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) n (tags h) (t:=0) le_rfl).2.1
    have he : s = 0 := Option.some.inj (hout.symm.trans hzero)
    subst s
    rw [hm.1]
    have htop := reference_lengths hv r.Ta hv.2.2.1.le (turn n)
    exact ⟨⟨(by norm_num : (15:ℝ)/16≤1).trans htop.1.1,htop.1.2.trans (by norm_num)⟩,
      ⟨(by norm_num : (15:ℝ)/16≤1).trans htop.2.1,htop.2.2.trans (by norm_num)⟩⟩

/-- Both the compact-stage receiving balls and the smaller balls made from the
literal pair entry radius. An allowance of `32*r` gives physical radii `4*r*d`
and `8*r*d` for the eighth and quarter balls. -/
def LocalBounds (C : Constants) (h : Pair q L N hq) (H : ℝ) (κ : Compactness.Branch)
    (ν : ℕ → Fin 4 → ℝ → Plane → ℝ) (n : ℕ) (i : Fin 4) (t : ℝ) : Prop :=
  let A := ClosedNonselfExteriorEstimates.At q L C.cstar N n strength ν i t
  A (Lemma42StageGeometry.allowance C h H (branchMode κ) t n) ∧ A C.cstar ∧
    (branchMode κ = 1 → ∀ s ≤ t, outgoing q L N n H C.hStar C.Rout (tags h) = some s → A (32*pairRadius h n s))

private theorem restrict_ball {C : Constants} {n : ℕ} {i : Fin 4} {t a b : ℝ}
    {ν : ℕ → Fin 4 → ℝ → Plane → ℝ} (ha : ClosedNonselfExteriorEstimates.At q L C.cstar N n strength ν i t a)
    (hb : b ≤ a) : ClosedNonselfExteriorEstimates.At q L C.cstar N n strength ν i t b := by
  intro k hk x hx
  exact ha k hk x (Metric.closedBall_subset_closedBall
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Scales.d_pos q L n).le) (by norm_num)) hx)

/-- All five estimates of Lemma 4.2, on the actual physical tags of the
given finite Euler pair. The one extension represents every closed-time
material derivative. Only the prior scalar scale and reference choices
and the paper's simultaneous bootstrap regime are inputs. -/
theorem on_regime (h : Pair q L N hq) :
    ∃ μ : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ,
      let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
      (∀ κ, ∃ (R : ℝ) (X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)),
        PreservedHierarchyExteriorCosts.Preserves q L N strength (Lemma42FinitePair.datum h κ) R X (Lemma42FinitePair.initial h κ) (μ κ)) ∧
      Lemma42FinitePair.Agrees h ν ∧ ∀ (C : Constants) (B : BootstrapRegimeComparison.Constants) (r : Reference) (H : ℝ),
        Real.log 8 ≤ L → Real.log 2 ≤ 3*Scales.alpha q*L → Scales.h L/2 ≤ C.δloc →
        C.δarc ≤ 1/128 → 4 ≤ C.c₀*C.Kout → Regime C B r h H →
        (∀ n ≤ N, PreservedHierarchyExteriorCosts.Bounds q L H C.δloc (C.cstar/2) N n strength ν (fun κ => reference h (branchMode κ))) ∧
        ∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ n ≤ N, ∀ i, LocalBounds C h H κ (ν κ) n i t := by
  obtain ⟨μ,hp,hν,hb⟩ := Lemma42FinitePair.exists_extensions h
  refine ⟨μ,hp,hν,?_⟩
  intro C B r H hL hScale hmargin hδ hcone hRegime
  obtain ⟨h3,hv,turn,hm,hg,_⟩ := hRegime
  have hstatic : Lemma42StageGeometry.Static C r.orbit := by
    have hlen := (reference_lengths hv r.Ta hv.2.2.1.le (Circle.exp 0)).1.2
    have hTa : r.Ta ∈ Icc (0:ℝ) C.Tplus := ⟨hv.2.2.1.le,hv.2.2.2.1.le⟩
    obtain ⟨hpos,_,_,_,_,_,_,_,_,_,_,hchart,harc,_⟩ := hv
    let y := RotationNormalization.rotateConfiguration (Circle.exp 0) (r.config r.Ta)
    have hy : y ∈ SourceArcSetGeometry.arcSet C.Tplus r.config := ⟨r.Ta,hTa,0,⟨le_rfl,by positivity⟩,rfl⟩
    have hδpos : 0<C.δarc := hpos.2.2.2.2.2.1
    have hsep := (harc y (by rw [Metric.infDist_zero_of_mem hy]; positivity)).1 0 2 (by decide)
    change 2*C.cstar ≤ ‖d₁ y‖ at hsep
    change ‖d₁ y‖ ≤ 23/16 at hlen
    have hc0 : 0<C.cstar := hpos.2.2.2.2.1
    refine ⟨?_,by linarith only [hsep,hlen],hcone,fun z hnear => (harc z hnear).1⟩
    intro p hU hV hA hξ i j hij
    exact (show C.cstar ≤ 4*C.cstar from by linarith only [hc0]).trans ((hchart p ⟨hU,hV,hA,hξ⟩).2.2.1 i j hij)
  have he := entry h3 hv hδ hm hg
  obtain ⟨hremote,hlocal⟩ := hb C r.orbit H _ h3 hL hScale hmargin hstatic he hg
  refine ⟨hremote,?_⟩
  intro κ t ht n hn i
  have hA := hlocal κ t ht n hn i
  refine ⟨hA, restrict_ball (C:=C) hA ?_,?_⟩
  · classical
    unfold Lemma42StageGeometry.allowance
    split_ifs
    · exact hstatic.compactGap
    · exact le_rfl
  · intro hmode s hst hout
    have hp : inStage q L N n H C.hStar C.Rout (tags h) (branchMode κ) .pair t := ⟨hmode,s,hst,hout⟩
    apply restrict_ball (C:=C) hA
    simpa only [Lemma42StageGeometry.allowance,if_pos hp] using (Lemma42StageGeometry.receiving_radii he hn hout).1

/-- Once the source constants are fixed, one sufficiently large scale works
for every finite cutoff, both branches, every stopped duration and all indices. -/
theorem eventually_all_cutoffs {q : ℝ} (h3 : 3≤q) (hq : 1<q) (C : Constants) (hδloc : 0<C.δloc)
    (hδ : C.δarc ≤ 1/128) (hcone : 4≤C.c₀*C.Kout) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (N : ℕ) (h : Pair q L N hq),
      ∃ μ : Compactness.Branch → ℕ → Fin 4 → ℝ → Plane → ℝ,
        let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
        (∀ κ, ∃ (R : ℝ) (X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)),
          PreservedHierarchyExteriorCosts.Preserves q L N strength (Lemma42FinitePair.datum h κ) R X (Lemma42FinitePair.initial h κ) (μ κ)) ∧
        Lemma42FinitePair.Agrees h ν ∧ ∀ (B : BootstrapRegimeComparison.Constants) (r : Reference) (H : ℝ),
          Regime C B r h H →
          (∀ n ≤ N, PreservedHierarchyExteriorCosts.Bounds q L H C.δloc (C.cstar/2) N n strength ν (fun κ => reference h (branchMode κ))) ∧
          ∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ n ≤ N, ∀ i, LocalBounds C h H κ (ν κ) n i t := by
  filter_upwards [Scales.eventually_scale_admissible h3,Scales.ConcentricMarginParameters.eventually_margin hδloc 1] with L hL hm
  intro N h
  obtain ⟨μ,hp,hν,hb⟩ := on_regime h
  exact ⟨μ,hp,hν,fun B r H => hb C B r H hL.1 hL.2 (by simpa only [mul_one] using hm) hδ hcone⟩

end EulerLean.Patch.Lemma42Definition41
