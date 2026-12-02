import EulerLean.Euler.IntervalLogarithmicFlowEstimate
import EulerLean.Foundation.TimeReflectionCosts

/-!
# Genuine backward maps from any given bounded-speed regular flow

Source PDF65, (6.9). For an ACTUAL invertible interval RLF X with its given
per-time inverse Y, define B_tau(s)=X(tau-s) o Y(tau). Its inverse is the actual
map X(tau) o Y(tau-s). Individual measure preservation and true a.e. inverse
identities prove every inverse/MP condition, with no uniqueness or group oracle.

The real AC FTC and genuine a.e. velocity bounds control all pairs of times.
Actual skew MP pulls the spacetime speed bound back BEFORE Fubini, yielding
ONE conull set of labels on which the entire original trajectory is Lipschitz.
Pulling that set through the actual MP inverse at tau makes the backward paths
Lipschitz, hence AC. Reflection transfers genuine original ODE jets before the
affine chain rule gives the exact NEGATIVE backward drift.

The backward endpoint agrees a.e. with the SAME original inverse at each tau.
No uncountable intersection over terminal times, Osgood modulus, vorticity bound,
backward-flow existence assumption or path-regularity oracle is used. A genuine
original RLF and a spacetime a.e. bounded speed remain inputs. In particular,
this constructs backward flows from existing flows; rough forward-flow existence
for the limiting drift remains a separate mathematical obligation.
-/

noncomputable section
namespace EulerLean.Euler.BackwardRegularFlow
open Set Filter MeasureTheory Measure
open scoped Topology NNReal

def backward (X Y : ℝ → Plane → Plane) (τ s : ℝ) (x : Plane) : Plane :=
  X (τ-s) (Y τ x)

def inverse (X Y : ℝ → Plane → Plane) (τ s : ℝ) (x : Plane) : Plane :=
  X τ (Y (τ-s) x)

/-- Genuine AC and bounded actual a.e. velocity jets control all pairs of times. -/
theorem norm_sub_le_of_ac_speed {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {f v : ℝ → Plane} (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt f (v t) t ∧ ‖v t‖ ≤ U)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖f t-f s‖ ≤ U*|t-s| := by
  have hforward {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      ‖f b-f a‖ ≤ U*(b-a) := by
    apply Flow.norm_sub_le_of_ac_ae_hasDerivAt hab hU
      (hf.mono (by simpa only [uIcc_of_le hab, uIcc_of_le hT] using Icc_subset_Icc ha.1 hb.2))
    exact hv.filter_mono (ae_mono
      (Measure.restrict_mono (Ioo_subset_Ioo ha.1 hb.2) le_rfl))
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hforward hs ht hst
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact hforward ht hs hts

/-- Actual skew MP and Fubini pull the speed along the original trajectories,
then true AC calculus gives a common-label Lipschitz bound on the whole interval. -/
theorem trajectories_lipschitz {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {u X Y : ℝ → Plane → Plane} (hf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hspeed : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖u p.1 p.2‖ ≤ U) :
    ∀ᵐ x : Plane, LipschitzOnWith U.toNNReal (fun t ↦ X t x) (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hm := IntervalLogarithmicFlowEstimate.measurable_clampedMap hT hf.measurable
  have hMP : ∀ᵐ t ∂μ, MeasurePreserving (IntervalLogarithmicFlowEstimate.clampedMap hT X t)
      volume volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : IntervalLogarithmicFlowEstimate.clampedMap hT X t = X t :=
      funext fun x ↦ IntervalLogarithmicFlowEstimate.clampedMap_eq hT X ht x
    rw [heq]
    exact (hf.inverse_at t ht).measurePreserving
  have hskew : MeasurePreserving (fun p : ℝ × Plane ↦
      (p.1, IntervalLogarithmicFlowEstimate.clampedMap hT X p.1 p.2))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product hm (hMP.mono fun _ ht ↦ ht.map_eq)
  have hl := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae
    (hskew.quasiMeasurePreserving.ae hspeed))
  filter_upwards [hf.trajectories, hl] with x hx hb
  have hjet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun s ↦ X s x) (u t (X t x)) t ∧ ‖u t (X t x)‖ ≤ U := by
    filter_upwards [hx.2.2,
      hb.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t ht hs htm
    change ‖u t (IntervalLogarithmicFlowEstimate.clampedMap hT X t x)‖ ≤ U at hs
    rw [IntervalLogarithmicFlowEstimate.clampedMap_eq hT X (Ioo_subset_Icc_self htm)] at hs
    exact ⟨ht, hs⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hs t ht
  simpa only [Real.coe_toNNReal _ hU, dist_eq_norm, Real.norm_eq_abs] using
    norm_sub_le_of_ac_speed hT hU hx.1 hjet ht hs

/-- The SAME actual forward maps and per-time inverses construct genuine
backward RLFs. The proof uses no Osgood modulus or backward-flow existence oracle. -/
theorem regularFlow {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    {u X Y : ℝ → Plane → Plane} (hf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hspeed : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod volume), ‖u p.1 p.2‖ ≤ U)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Flow.IsInvertibleRegularLagrangianFlowOn τ (fun s x ↦ -u (τ-s) x)
      (backward X Y τ) (inverse X Y τ) := by
  have htime (s : ℝ) (hs : s ∈ Icc 0 τ) : τ-s ∈ Icc 0 T := by
    constructor <;> linarith [hs.1, hs.2, hτ.2]
  have hiτ := hf.inverse_at τ hτ
  refine ⟨?_, ?_, ?_⟩
  · let clock : Icc (0 : ℝ) τ → Icc (0 : ℝ) T := fun s ↦ ⟨τ-s, htime s s.property⟩
    have hc : Continuous clock := (continuous_const.sub continuous_subtype_val).subtype_mk _
    exact hf.measurable.comp ((hc.measurable.comp measurable_fst).prodMk
      (hiτ.measurable_inverse.comp measurable_snd))
  · intro s hs
    have hir := hf.inverse_at (τ-s) (htime s hs)
    refine ⟨hir.measurePreserving.comp hiτ.inverse_measurePreserving,
      hiτ.measurePreserving.measurable.comp hir.measurable_inverse, ?_, ?_⟩
    · filter_upwards [hiτ.inverse_measurePreserving.quasiMeasurePreserving.ae hir.left_inverse_ae,
        hiτ.right_inverse_ae] with x hx hτx
      change X τ (Y (τ-s) (X (τ-s) (Y τ x))) = x
      rw [hx]
      exact hτx
    · filter_upwards [hir.inverse_measurePreserving.quasiMeasurePreserving.ae hiτ.left_inverse_ae,
        hir.right_inverse_ae] with x hx hrx
      change X (τ-s) (Y τ (X τ (Y (τ-s) x))) = x
      rw [hx]
      exact hrx
  · filter_upwards [hiτ.inverse_measurePreserving.quasiMeasurePreserving.ae
        (trajectories_lipschitz hT hU hf hspeed),
      hiτ.inverse_measurePreserving.quasiMeasurePreserving.ae hf.trajectories,
      hiτ.right_inverse_ae] with x hLip hx hinit
    have hbackLip : LipschitzOnWith U.toNNReal (fun s ↦ backward X Y τ s x) (uIcc 0 τ) := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hLip ⊢
      intro s hs t ht
      have hs' : s ∈ Icc 0 τ := by simpa only [uIcc_of_le hτ.1] using hs
      have ht' : t ∈ Icc 0 τ := by simpa only [uIcc_of_le hτ.1] using ht
      have hd : dist (τ-s) (τ-t) = dist s t := by
        rw [Real.dist_eq, Real.dist_eq, show τ-s-(τ-t)=t-s by ring, abs_sub_comm]
      simpa only [backward, hd] using hLip (τ-s) (htime s hs') (τ-t) (htime t ht')
    refine ⟨hbackLip.absolutelyContinuousOnInterval, ?_, ?_⟩
    · simpa only [backward, sub_zero] using hinit
    · have hjetcc : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 τ)),
          HasDerivAt (fun s ↦ X s (Y τ x)) (u r (X r (Y τ x))) r := by
        have hwhole := hx.2.2
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hwhole
        exact hwhole.filter_mono
          (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl))
      have hbackjet := (TimeReflectionCosts.measurePreserving_time τ).quasiMeasurePreserving.ae hjetcc
      filter_upwards [hbackjet.filter_mono
        (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with s hs
      simpa only [backward, Function.comp_def, id_eq, neg_one_smul] using
        hs.scomp s ((hasDerivAt_id s).const_sub τ)

/-- The actual backward endpoint agrees a.e. with the SAME given inverse.
The exceptional label set may depend on the terminal time. -/
theorem endpoint_eq_inverse {T : ℝ} {u X Y : ℝ → Plane → Plane}
    (hf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    backward X Y τ τ =ᵐ[volume] Y τ := by
  filter_upwards [(hf.inverse_at τ hτ).inverse_measurePreserving.quasiMeasurePreserving.ae
    hf.trajectories] with x hx
  simpa only [backward, sub_self] using hx.2.1

end EulerLean.Euler.BackwardRegularFlow
