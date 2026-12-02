import EulerLean.Patch.BootstrapArcRadiusRate
import EulerLean.Foundation.TransverseCrossing

/-! Lemma 5.8 on the original stopped interval. The actual signed
positive entry supplies the material data for every tested prefix.
When the section neighborhood lies inside the common interval, its
unique outgoing hit has the physical derivative of the stored radius. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open SourceSectionRadius SourceNormalizationJetsC1 BootstrapArcCentroidJets
open scoped Topology

namespace Lemma58

theorem physical_jet {q L ts s g : ℝ} {N n : ℕ} {hq : 1 < q} (h : Pair q L N hq)
    (hj : HasDerivAt (fun u => radius (state h n ts u)) g s) :
    HasDerivAt (fun t => radius (centers h 1 n t)) (((d q L n)^2/tau q L n)*g) (time ts (tau q L n) s) := by
  let τ := tau q L n
  let d₀ := d q L n
  let t := time ts τ s
  let v := fun t : ℝ => (t-ts)/τ
  have hτ : τ ≠ 0 := (tau_pos q L n).ne'
  have hvt : v t=s := by dsimp only [v,t,time]; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ]
  have htv (t : ℝ) : time ts τ (v t)=t := by dsimp only [time,v]; rw [mul_div_cancel₀ _ hτ]; ring
  have hj' : HasDerivAt (fun u => radius (state h n ts u)) g (v t) := by rwa [hvt]
  have hv : HasDerivAt v (1/τ) t := ((hasDerivAt_id t).sub_const ts).div_const τ
  have hcomp : HasDerivAt (fun t => d₀^2*radius (state h n ts (v t))) ((d₀^2/τ)*g) t := by
    simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_assoc,one_mul] using!
      (hj'.scomp t hv).const_mul (d₀^2)
  apply hcomp.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  change radius (centers h 1 n t) = d₀^2*radius (centered h 1 n (time ts τ (v t)))
  rw [htv]
  dsimp only [centered]
  rw [SourceSectionRadiusScaling.radius_normalized,←mul_assoc,
    mul_inv_cancel₀ (sq_pos_of_pos (d_pos q L n)).ne',one_mul]

end Lemma58

theorem lemma_5_8 {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (B : BootstrapRegimeComparison.Constants) (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16)
    (ha : C.δarc ≤ 1/128) (hk : 4 ≤ C.c₀*C.Kout) :
    ∃ w > (0:ℝ), w < r.Ta ∧ r.Ta+w < C.Tplus ∧ ∀ ε > (0:ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ {H ts : ℝ} {N n : ℕ} {hq : 1 < q} {h : Pair q L N hq},
        Regime C B r h H → n < N → positive q L N n H C.hStar C.Rout (tags h) = some ts →
        ∀ turn : ℕ → Circle, Matched C r h H turn →
        let τ := tau q L n
        (∀ S ∈ Icc (0:ℝ) C.Tplus, ts+τ*S ≤ H → ∀ s ∈ Icc (0:ℝ) S,
          ‖state h n ts s-RotationNormalization.rotateConfiguration (turn n) (r.config s)‖ < ε ∧
          Metric.infDist (state h n ts s) (SourceArcSetGeometry.arcSet C.Tplus r.config) < C.δarc/2) ∧
        (ts+τ*(r.Ta+w) ≤ H → ∃ tout ∈ Ioo ts (ts+τ*(r.Ta+w)),
          outgoing q L N n H C.hStar C.Rout (tags h) = some tout ∧
          let u := (tout-ts)/τ
          radius (centers h 1 n tout) = (d q L n)^2*C.Rout ∧ |u-r.Ta| < ε ∧
          ‖centered h 1 n tout-RotationNormalization.rotateConfiguration (turn n) (r.config r.Ta)‖ < ε ∧
          (r.gstar/4)*|u-r.Ta| ≤ |radius (state h n ts r.Ta)-C.Rout| ∧
          (∃ g ≥ ((d q L n)^2/τ)*(r.gstar/4), HasDerivAt (fun t => radius (centers h 1 n t)) g tout) ∧
          ∀ t ∈ Icc ts (ts+τ*(r.Ta+w)), radius (centers h 1 n t) = (d q L n)^2*C.Rout → t=tout) := by
  obtain ⟨w,hw,hwT,hwE,hjets⟩ := BootstrapArcRadiusRate.exists_band h3 hv B hU hδ ha hk
  have hTa := hv.2.2.1
  have hTp := hTa.trans hv.2.2.2.1
  have hδa := hv.1.2.2.2.2.2.1
  have hgstar := hv.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,hpre⟩ := BootstrapArcMaterial.exists_prefix_bounds (Crot:=C.Crot) h3 hTp.le
    hv.1.2.2.2.2.1 hv.1.1 hv.1.2.1.le r hv.2.1 hv.2.2.2.2.2.2.1
  refine ⟨w,hw,hwT,hwE,?_⟩
  intro ε hε
  let e := min ε w
  obtain ⟨b,_,hbe,_,_,hfirst⟩ := BootstrapArcDeadline.before_deadline h3 hv B hU hδ ha hk (lt_min hε hw)
  let ξ := min ε (C.δarc/2)
  have hξ : 0 < ξ := lt_min hε (half_pos hδa)
  filter_upwards [hpre C B rfl rfl rfl hU hδ ha hk ξ hξ,hjets,hfirst] with L hP hJ hF
  intro H ts N n hq h hg hn hit turn hturn
  let τ := tau q L n
  have hτ : 0 < τ := tau_pos q L n
  have hh := hg.2.2.choose_spec.2.1.1
  have hts := (BootstrapArcMaterial.at_positive hg hn hit).1
  constructor
  · intro S hS hend s hs
    have hp := (hP hg hn hit hS.1 hS.2 hend turn hturn).2.2.2.2 s hs
    exact ⟨hp.2.2.1.trans_le (min_le_left _ _),hp.2.2.2.trans_le (min_le_right _ _)⟩
  intro hend
  let S := r.Ta+w
  have hS : S ∈ Icc (0:ℝ) C.Tplus := ⟨add_nonneg hTa.le hw.le,hwE.le⟩
  have hb : b < w := hbe.trans_le (min_le_right ε w)
  have hright : ts+τ*(r.Ta+b) < ts+τ*S :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hb) hτ)
  obtain ⟨tout,htout,hout,hclock,hstate⟩ := hF hg hn hit (hright.le.trans hend) turn hturn
  obtain ⟨htnative,hroot,hprev⟩ := (BootstrapFiniteSections.outgoing_iff h h3 hh hn hit).mp hout
  let u := (tout-ts)/τ
  have hinv (t : ℝ) : time ts τ ((t-ts)/τ)=t := by
    dsimp only [time]; rw [mul_div_cancel₀ _ hτ.ne']; ring
  have huT : time ts τ u=tout := hinv tout
  have hu : u ∈ Ioo (r.Ta-w) S := by
    obtain ⟨hl,hr⟩ := abs_lt.mp (hclock.trans_le (min_le_right ε w))
    constructor <;> dsimp only [u,S] at * <;> linarith only [hl,hr]
  have hleft := sub_pos.mpr hwT
  have hmap {s : ℝ} (hs : s ∈ Icc (0:ℝ) S) : time ts τ s ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg hts.1 (mul_nonneg hτ.le hs.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans (hend.trans hh.2)⟩
  let f := fun s => radius (state h n ts s)-C.Rout
  have hcomp : Continuous (time ts τ) := by unfold time; fun_prop
  have hf : ContinuousOn f (Icc (r.Ta-w) S) := by
    have hYC := ((BootstrapFiniteSections.monitors_continuous h h3 n).2.comp hcomp.continuousOn
      (show MapsTo (time ts τ) (Icc (0:ℝ) S) (Icc (0:ℝ) 1) from fun _ hs => hmap hs)).congr
      (fun s hs => BootstrapArcDeadline.centered_radius h h3 n (hmap hs))
    exact (hYC.sub continuousOn_const).mono (Icc_subset_Icc_left hleft.le)
  have hj {s : ℝ} (hs : s ∈ Ioo (r.Ta-w) S) :
      ∃ g ≥ r.gstar/4, HasDerivAt (fun v => radius (state h n ts v)) g s := by
    apply hJ hg hn hit hS hend s ⟨hleft.trans hs.1,hs.2⟩
    exact abs_le.mpr ⟨by linarith only [hs.1],by dsimp only [S] at hs; linarith only [hs.2]⟩
  have hdf {s : ℝ} (hs : s ∈ Ioo (r.Ta-w) S) : HasDerivAt f (deriv f s) s ∧ r.gstar/4 ≤ deriv f s := by
    obtain ⟨g,hg',hd⟩ := hj hs
    have hfd : HasDerivAt f g s := hd.sub_const _
    rw [hfd.deriv]
    exact ⟨hfd,hg'⟩
  have hfu : f u = 0 := by
    change radius (centered h 1 n (time ts τ u))-C.Rout=0
    rw [huT,BootstrapArcDeadline.centered_radius h h3 n ⟨hts.1.trans htnative.1,htnative.2.trans hh.2⟩,hroot,sub_self]
  have huclosed := Ioo_subset_Icc_self hu
  have hbandTa : r.Ta ∈ Icc (r.Ta-w) S := ⟨sub_le_self _ hw.le,le_add_of_nonneg_right hw.le⟩
  have hdist := TransverseCrossing.root_distance_le hf (fun _ hs => (hdf hs).2)
    (fun _ hs => (hdf hs).1.differentiableAt.differentiableWithinAt) huclosed hbandTa hfu
  have hD := BootstrapFiniteSections.physical_radius h h3 n ⟨hts.1.trans htnative.1,htnative.2.trans hh.2⟩
  refine ⟨tout,⟨htout.1,htout.2.trans hright⟩,hout,hD.trans (congrArg _ hroot),
    hclock.trans_le (min_le_left ε w),hstate.trans_le (min_le_left ε w),hdist,?_,?_⟩
  · obtain ⟨g,hg',hd⟩ := hj hu
    have hPhys := Lemma58.physical_jet h hd
    rw [huT] at hPhys
    exact ⟨_,mul_le_mul_of_nonneg_left hg' (div_nonneg (sq_nonneg _) hτ.le),hPhys⟩
  · intro t ht hR
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨hts.1.trans ht.1,ht.2.trans (hend.trans hh.2)⟩
    rw [BootstrapFiniteSections.physical_radius h h3 n ht1] at hR
    have he := mul_left_cancel₀ (sq_pos_of_pos (d_pos q L n)).ne' hR
    by_cases hb' : t < tout
    · exact (hprev t ⟨ht.1,hb'⟩ he).elim
    · let v := (t-ts)/τ
      have huv : u ≤ v := div_le_div_of_nonneg_right (sub_le_sub_right (le_of_not_gt hb') ts) hτ.le
      have hvS : v ≤ S := by
        apply (div_le_iff₀ hτ).mpr
        linarith only [ht.2,mul_comm τ S]
      have hfv : f v = 0 := by
        change radius (centered h 1 n (time ts τ v))-C.Rout=0
        rw [hinv t,BootstrapArcDeadline.centered_radius h h3 n ht1,he,sub_self]
      have hmono : StrictMonoOn f (Icc (r.Ta-w) S) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) hf (by
          rw [interior_Icc]
          exact fun s hs => (div_pos hgstar (by norm_num : (0:ℝ)<4)).trans_le (hdf hs).2)
      have heq := hmono.injOn (show v ∈ Icc (r.Ta-w) S from ⟨huclosed.1.trans huv,hvS⟩)
        huclosed (hfv.trans hfu.symm)
      exact (hinv t).symm.trans ((congrArg (time ts τ) heq).trans huT)

end EulerLean.Patch
