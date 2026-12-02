import EulerLean.Patch.BootstrapMacroConfinement

/-!
# Relative support on the common interval of Proposition 4.5

Page 38 estimates the distance of every point of a material disk from
the translating macro center. The four terms come from the initial
centroid, the companion and remote velocities, and the full-age core
radius of the current stage. The same hierarchy scale works for every
finite cutoff, every closed physical time and both prepared histories.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.Proposition45RelativeSupport

open Euler Vortex Scales
open Set Filter MeasureTheory CorrectedEnergyStatic
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open scoped Topology

/-- The normalized physical distance to the component centroid, retaining the paper's core power. -/
theorem core_at {q L H t : ℝ} {N n : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀}
    {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hr : Regime C B r h H) (hL : 0 ≤ L) (mode : Fin 2) (hn : n ≤ N) (ht : t ∈ Icc (0 : ℝ) H)
    (st : Stage) (hs : inStage q L N n H C.hStar C.Rout (tags h) mode st t)
    (i : Fin 4) {x : Plane} (hx : x ∈ SourceEssentialSupport.essentialSupport (tags h mode n i t)) :
    ‖x-BootstrapFinitePair.centers h mode n t i‖ / R L n ≤
      2 * C.patchAllowance st * (2 : ℝ)^(2 / 5 : ℝ) * Scales.h L * etaStar q L^(1 / 45 : ℝ) := by
  obtain ⟨hq,_,_,_,hg,_⟩ := hr
  have hgeometry := hg.2.2 mode n hn t ht
  have hC : 0 ≤ 2 * C.patchAllowance st := by
    obtain ⟨_,_,_,_,_,_,_,_,hrot,harc,hpair,_⟩ := hg.2.1
    cases st <;> simp only [Constants.patchAllowance] <;> positivity
  have hk := (isCompact_closedBall (reference h mode t + (R L n : Plane)) (C.δloc * R L n)).of_isClosed_subset
    (SourceEssentialSupport.isClosed_essentialSupport _) ((hgeometry.2.1 i).trans Metric.ball_subset_closedBall)
  have he := div_nonneg ht.1 (tau_pos q L n).le
  have hcap := ((BootstrapPatchQuantity.le_iff (d_pos q L n) (eta_pos q L n) he hk ⟨x,hx⟩).mp
    (hgeometry.2.2.1 st hs i)).2.2.2 hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hcap
  have hη := SourceEtaSmall.eta_le_etaStar hq hL n
  have hRadius := SupportScale.polynomialRadius_le (eta_pos q L n) (hη.trans (etaStar_le_one hq hL)) he hgeometry.1
  have hStar : eta q L n^(1 / 45 : ℝ) ≤ etaStar q L^(1 / 45 : ℝ) :=
    Real.rpow_le_rpow (eta_pos q L n).le hη (by norm_num)
  have hpow : 0 ≤ (2 : ℝ)^(2 / 5 : ℝ) := by positivity
  have hUniformRadius := hRadius.trans (mul_le_mul_of_nonneg_left hStar hpow)
  have hnneg : 0 ≤ SupportScale.polynomialRadius (eta q L n) (t/tau q L n) := by
    unfold SupportScale.polynomialRadius
    positivity [eta_pos q L n]
  have hscale := mul_le_mul (NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL n) hUniformRadius hnneg
    (mul_nonneg (h_pos L).le (R_pos L n).le)
  apply (div_le_iff₀ (R_pos L n)).mpr
  exact (hcap.trans (mul_le_mul_of_nonneg_left hscale hC)).trans_eq (by ring)

/-- The four terms in the physical relative-support bound on page 38. -/
theorem eventually_all_cutoffs {q : ℝ} (hq : 3 ≤ q) {C : Constants} {r : Reference}
    (hv : r.valid C) (hδ : C.δarc ≤ 1 / 128) (hcone : 4 ≤ C.c₀ * C.Kout) (v : VortexState) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H ψ : ℝ}
      {B : BootstrapRegimeComparison.Constants}, Regime C B r h H → Prepared h C.BRef v ψ →
      ∀ mode (n : ℕ), n ≤ N → ∀ t ∈ Icc (0 : ℝ) H, ∀ (st : Stage),
        inStage q L N n H C.hStar C.Rout (tags h) mode st t →
        ∀ (i : Fin 4) (x : Plane), x ∈ SourceEssentialSupport.essentialSupport (tags h mode n i t) →
          ‖x-(reference h mode t+(R L n : Plane))‖ / R L n ≤
            max 2 ‖ConfigurationField.centralState v.1 v.2‖ * Scales.h L +
            (256/C.cstar^2+8/C.cstar) * Scales.h L^(beta q-1) + 136*Scales.h L^beta q +
            2 * C.patchAllowance st * (2 : ℝ)^(2 / 5 : ℝ) * Scales.h L * etaStar q L^(1 / 45 : ℝ) := by
  obtain ⟨hloc, _, _, _, hc, _, _, _, _, _, _, _, _, _, _, hB, _⟩ := hv.1
  have hh : Tendsto Scales.h atTop (𝓝 (0 : ℝ)) := Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [Scales.eventually_scale_admissible hq, ReferenceBox.eventually_all_small hq hB.le
    (show (0 : ℝ) < 1 / 16 by norm_num), hh.eventually (gt_mem_nhds hloc)] with L hm hw hsmall
  intro N hq₀ h H ψ B hr hp mode n hn t ht st hst i x hx
  let b := BootstrapFinitePair.centers h mode n t i
  let Z := reference h mode t
  let b₀ := h.initialCenters mode n i
  let initialFactor := max 2 ‖ConfigurationField.centralState v.1 v.2‖
  let velocityFactor := 256/C.cstar^2+8/C.cstar
  let coreBound := 2 * C.patchAllowance st * (2 : ℝ)^(2 / 5 : ℝ) * Scales.h L * etaStar q L^(1 / 45 : ℝ)
  have hr0 := hr
  obtain ⟨_,_,_,_,hg,_⟩ := hr0
  have hL := (L_pos_of_log_eight_le hm.1).le
  have he : ‖x-b‖ ≤ coreBound*R L n := (div_le_iff₀ (R_pos L n)).mp (core_at hr hL mode hn ht st hst i hx)
  have hstart := BootstrapMacroConfinement.initial_offset hp hw.2 mode hn i
  have hInitialFactor : 0 ≤ initialFactor := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hinit : ‖b₀-(R L n:Plane)‖ ≤ initialFactor*(Scales.h L * R L n) :=
    hstart.trans (mul_le_mul_of_nonneg_left (NonselfCentroidBallSpatial.d_le_h_mul_radius hq hL n) hInitialFactor)
  have hmove := BootstrapCentroidDrift.moves_with_reference hr hm.1 hm.2
    (by linarith only [hsmall,hloc]) hδ hcone mode hn i ht
  have hunit : t ≤ 1 := ht.2.trans hg.1.2
  have hj : ‖(b-Z)-b₀‖ ≤ OriginalMacroConfinementScale.speed q L C.cstar n :=
    hmove.trans (mul_le_of_le_one_right (OriginalMacroConfinementScale.speed_nonneg hc n) hunit)
  have hclock : Gamma q L n/d q L n = d q L n/tau q L n := by
    unfold tau
    field_simp [(d_pos q L n).ne',(Gamma_pos q L n).ne']
  have hVelocityFactor : 0 ≤ velocityFactor := by
    dsimp [velocityFactor]
    positivity
  have hvel := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (R_pos L n)).mp (OutgoingPairMacroMarginSmall.speed_ratio hq hL n).2) hVelocityFactor
  change ‖(b-Z)-b₀‖ ≤ 136*Scales.h L^beta q*R L n+velocityFactor*(Gamma q L n/d q L n) at hj
  rw [hclock] at hj
  have rel := hj.trans (add_le_add le_rfl hvel)
  have hs : ‖x-(Z+(R L n:Plane))‖ ≤ ‖x-b‖+‖(b-Z)-b₀‖+‖b₀-(R L n:Plane)‖ := by
    rw [show x-(Z+(R L n:Plane)) = ((x-b)+((b-Z)-b₀)) + (b₀-(R L n:Plane)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply (div_le_iff₀ (R_pos L n)).mpr
  apply (hs.trans (add_le_add (add_le_add he rel) hinit)).trans_eq
  change _ = (initialFactor*Scales.h L + velocityFactor*Scales.h L^(beta q-1) +
    136*Scales.h L^beta q + coreBound)*R L n
  ring

end EulerLean.Patch.Proposition45RelativeSupport
