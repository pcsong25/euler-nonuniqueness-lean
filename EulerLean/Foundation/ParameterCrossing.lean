import EulerLean.Foundation.TransverseCrossing
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Actual parameter neighborhoods and continuous transverse-root selections

Source PDF67–68, the local exit-map calculus used by Corollary6.6.
Actual C1 scalar curves give actual compact-time value and derivative
paths. Continuity of the value-path map and actual derivative-path
continuity at the base parameter, together with an interior transverse
zero, DERIVE one open parameter neighborhood and one common time interval.
Every parameter in that neighborhood has a unique root in the interval.

The root selection is genuinely constructed by IVT/strict MVT uniqueness.
A quantitative MVT estimate with the DERIVED uniform derivative lower bound
then proves its actual continuity throughout that open neighborhood.
Neither crossing existence, a sign interval, a root map, nor root-map
continuity is assumed. Both crossing orientations use actual negation
calculus; the original time and section functions are retained.

This analytic helper does not assert a PDE criterion: the finite Euler
application must discharge both path-continuity hypotheses using its actual
transported centroid configuration. Only interior physical crossings are
covered; arbitrary representative endpoint jets are not supplied.
-/

noncomputable section
namespace EulerLean.ParameterCrossing
open Set Filter Metric
open scoped Topology

variable {Param : Type*} [TopologicalSpace Param] {a b : ℝ}

def valuePath (f : Param → ℝ → ℝ) (hf : ∀ p, ContDiff ℝ 1 (f p)) (p : Param) : C(Icc a b,ℝ) :=
  ⟨fun t ↦ f p t,(hf p).continuous.comp continuous_subtype_val⟩

def derivativePath (f : Param → ℝ → ℝ) (hf : ∀ p, ContDiff ℝ 1 (f p)) (p : Param) : C(Icc a b,ℝ) :=
  ⟨fun t ↦ deriv (f p) t,(hf p).continuous_deriv_one.comp continuous_subtype_val⟩

lemma positive_interval {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {t : ℝ}
    (ht : t ∈ Ioo a b) (hd : 0 < deriv f t) :
    ∃ l u m : ℝ, a < l ∧ l < t ∧ t < u ∧ u < b ∧ 0 < m ∧
      ∀ x ∈ Icc l u, m ≤ deriv f x := by
  have hnear : {x : ℝ | deriv f t / 2 < deriv f x} ∈ 𝓝 t :=
    hf.continuous_deriv_one.continuousAt (lt_mem_nhds (by linarith : deriv f t / 2 < deriv f t))
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds ht) hnear)
  let l := t-e/2
  let u := t+e/2
  have hsub : Icc l u ⊆ ball t e := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp only [l,u] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hlu : l ≤ u := by dsimp only [l,u]; linarith
  have hl := hball (hsub (left_mem_Icc.mpr hlu))
  have hu := hball (hsub (right_mem_Icc.mpr hlu))
  refine ⟨l,u,deriv f t/2,hl.1.1,?_,?_,hu.1.2,half_pos hd,fun x hx ↦ (hball (hsub hx)).2.le⟩
  · dsimp only [l]; linarith
  · dsimp only [u]; linarith

theorem positive_selection {f : Param → ℝ → ℝ} (hf : ∀ p, ContDiff ℝ 1 (f p))
    (hF : Continuous (valuePath (a:=a) (b:=b) f hf)) {p₀ : Param}
    (hD : ContinuousAt (derivativePath (a:=a) (b:=b) f hf) p₀) {t : ℝ}
    (ht : t ∈ Ioo a b) (hz : f p₀ t = 0) (hd : 0 < deriv (f p₀) t) :
    ∃ l u : ℝ, a < l ∧ l < t ∧ t < u ∧ u < b ∧
      ∃ N : Set Param, IsOpen N ∧ p₀ ∈ N ∧
        (∀ p ∈ N, ∃! s : ℝ, s ∈ Icc l u ∧ f p s = 0) ∧
        ∃ r : Param → ℝ, r p₀ = t ∧ ContinuousOn r N ∧
          ∀ p ∈ N, r p ∈ Icc l u ∧ f p (r p) = 0 := by
  classical
  obtain ⟨l,u,m,hal,hlt,htu,hub,hm,hbase⟩ := positive_interval (hf p₀) ht hd
  have hlu : l < u := hlt.trans htu
  have hsub : Icc l u ⊆ Icc a b := Icc_subset_Icc hal.le hub.le
  have hmono : StrictMonoOn (f p₀) (Icc l u) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf p₀).continuous.continuousOn
    (by simpa only [interior_Icc] using fun x hx ↦ hm.trans_le (hbase x (Ioo_subset_Icc_self hx)))
  have hl : f p₀ l < 0 := by
    simpa only [hz] using hmono (left_mem_Icc.mpr hlu.le) (show t ∈ Icc l u from ⟨hlt.le,htu.le⟩) hlt
  have hu : 0 < f p₀ u := by
    simpa only [hz] using hmono (show t ∈ Icc l u from ⟨hlt.le,htu.le⟩) (right_mem_Icc.mpr hlu.le) htu
  have hconvD := ContinuousMap.tendsto_iff_tendstoUniformly.mp hD
  have hder : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ Ioo l u, m/2 ≤ deriv (f p) x := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hconvD (m/2) (half_pos hm)] with p hp
    intro x hx
    have hh := hp (⟨x,hsub (Ioo_subset_Icc_self hx)⟩ : Icc a b)
    change dist (deriv (f p₀) x) (deriv (f p) x) < m/2 at hh
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).2,hbase x (Ioo_subset_Icc_self hx)]
  have hfixed (s : Icc a b) : Continuous (fun p ↦ f p s) := (continuous_eval_const s).comp hF
  have hleft : ∀ᶠ p in 𝓝 p₀, f p l < 0 :=
    (hfixed ⟨l,hsub (left_mem_Icc.mpr hlu.le)⟩).continuousAt (gt_mem_nhds hl)
  have hright : ∀ᶠ p in 𝓝 p₀, 0 < f p u :=
    (hfixed ⟨u,hsub (right_mem_Icc.mpr hlu.le)⟩).continuousAt (lt_mem_nhds hu)
  let Good : Set Param := {p | (∀ x ∈ Ioo l u, m/2 ≤ deriv (f p) x) ∧ f p l < 0 ∧ 0 < f p u}
  have hGood : Good ∈ 𝓝 p₀ := by
    filter_upwards [hder,hleft,hright] with p hp hlp hup
    exact ⟨hp,hlp,hup⟩
  obtain ⟨N,hNG,hN,hpN⟩ := mem_nhds_iff.mp hGood
  have hex (p : Param) (hp : p ∈ N) : ∃! s : ℝ, s ∈ Icc l u ∧ f p s = 0 :=
    TransverseCrossing.unique_zero hlu (hf p).continuous.continuousOn
      (fun x hx ↦ (half_pos hm).trans_le ((hNG hp).1 x hx)) (hNG hp).2.1 (hNG hp).2.2
  let r (p : Param) : ℝ := if hp : p ∈ N then Classical.choose (hex p hp).exists else t
  have hr (p : Param) (hp : p ∈ N) : r p ∈ Icc l u ∧ f p (r p) = 0 := by
    simp only [r,dif_pos hp]
    exact Classical.choose_spec (hex p hp).exists
  have hr0 : r p₀ = t := (hex p₀ hpN).unique (hr p₀ hpN) ⟨⟨hlt.le,htu.le⟩,hz⟩
  have hcont : ContinuousOn r N := by
    intro p hp
    have hs := hr p hp
    have hvalue : Tendsto (fun q ↦ |f q (r p)|/(m/2)) (𝓝[N] p) (𝓝 0) := by
      have hh : Tendsto (fun q ↦ f q (r p)) (𝓝[N] p) (𝓝 (f p (r p))) :=
        ((hfixed ⟨r p,hsub hs.1⟩).tendsto p).mono_left nhdsWithin_le_nhds
      rw [hs.2] at hh
      simpa only [abs_zero,zero_div] using hh.abs.div_const (m/2)
    have hbound : ∀ᶠ q in 𝓝[N] p, dist (r q) (r p) ≤ |f q (r p)|/(m/2) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hh := TransverseCrossing.root_distance_le (hf q).continuous.continuousOn
        (hNG hq).1 ((hf q).differentiable (by norm_num)).differentiableOn (hr q hq).1 hs.1 (hr q hq).2
      rw [le_div_iff₀ (half_pos hm),Real.dist_eq]
      nlinarith only [hh]
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) hbound hvalue
  exact ⟨l,u,hal,hlt,htu,hub,N,hN,hpN,hex,r,hr0,hcont,hr⟩

/-- Both orientations give a genuinely continuous local root selection. -/
theorem local_selection {f : Param → ℝ → ℝ} (hf : ∀ p, ContDiff ℝ 1 (f p))
    (hF : Continuous (valuePath (a:=a) (b:=b) f hf)) {p₀ : Param}
    (hD : ContinuousAt (derivativePath (a:=a) (b:=b) f hf) p₀) {t : ℝ}
    (ht : t ∈ Ioo a b) (hz : f p₀ t = 0) (hd : deriv (f p₀) t ≠ 0) :
    ∃ l u : ℝ, a < l ∧ l < t ∧ t < u ∧ u < b ∧
      ∃ N : Set Param, IsOpen N ∧ p₀ ∈ N ∧
        (∀ p ∈ N, ∃! s : ℝ, s ∈ Icc l u ∧ f p s = 0) ∧
        ∃ r : Param → ℝ, r p₀ = t ∧ ContinuousOn r N ∧
          ∀ p ∈ N, r p ∈ Icc l u ∧ f p (r p) = 0 := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hFn : valuePath (a:=a) (b:=b) (fun p x ↦ -f p x) (fun p ↦ (hf p).neg) =
        fun p ↦ -(valuePath (a:=a) (b:=b) f hf p) := by
      funext p
      ext s
      rfl
    have hDn : derivativePath (a:=a) (b:=b) (fun p x ↦ -f p x) (fun p ↦ (hf p).neg) =
        fun p ↦ -(derivativePath (a:=a) (b:=b) f hf p) := by
      funext p
      ext s
      exact deriv.fun_neg
    have hFnC : Continuous (valuePath (a:=a) (b:=b) (fun p x ↦ -f p x) (fun p ↦ (hf p).neg)) := by
      rw [hFn]
      exact hF.neg
    have hDnC : ContinuousAt (derivativePath (a:=a) (b:=b) (fun p x ↦ -f p x) (fun p ↦ (hf p).neg)) p₀ := by
      rw [hDn]
      exact hD.neg
    have hh := positive_selection (fun p ↦ (hf p).neg) hFnC hDnC ht
      (by simp only [hz,neg_zero]) (by simpa only [deriv.fun_neg] using neg_pos.mpr hn)
    simpa only [neg_eq_zero] using hh
  · exact positive_selection hf hF hD ht hz hp

end EulerLean.ParameterCrossing
