import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Persistence of actual interior transverse crossings

Source PDF67–68, the scalar calculus step of Corollary6.6. Actual global
C1 curves and uniform convergence of their values AND derivatives imply
persistent unique nearby roots at every interior transverse zero. The
limiting derivative's continuity supplies a genuine common small interval;
no root, crossing time, sign interval or monotonicity is assumed.

The intermediate value theorem supplies the roots. A true derivative
lower bound and the primary mean value theorem give a quantitative root
estimate, hence convergence of ANY eventual root selection on the same
interval. The negative orientation is reduced by actual negation calculus.

This is an analytic helper. The PDE application must derive both uniform
convergences and the actual section jet from transported centroids. No
endpoint crossing persistence, parameter-dependent section, or full named
Corollary6.6 is asserted here.
-/

noncomputable section
namespace EulerLean.TransverseCrossing
open Set Filter Metric
open scoped Topology

lemma unique_zero {f:ℝ→ℝ} {a b:ℝ} (hab:a<b) (hf:ContinuousOn f (Icc a b))
    (hd:∀x∈Ioo a b,0<deriv f x) (ha:f a<0) (hb:0<f b) :
    ∃!t:ℝ,t∈Icc a b ∧ f t=0 := by
  have hm:StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hf
    (by simpa only [interior_Icc] using hd)
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hab.le hf (show (0:ℝ)∈Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  refine ⟨t,⟨ht,hz⟩,?_⟩
  intro s hs
  exact hm.injOn hs.1 ht (hs.2.trans hz.symm)

lemma root_distance_le {f:ℝ→ℝ} {a b m x t:ℝ} (hf:ContinuousOn f (Icc a b))
    (hd:∀s∈Ioo a b,m≤deriv f s) (hdiff:DifferentiableOn ℝ f (Ioo a b))
    (hx:x∈Icc a b) (ht:t∈Icc a b) (hz:f x=0) : m*|x-t|≤|f t| := by
  have hm := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf
    (by simpa only [interior_Icc] using hdiff) (by simpa only [interior_Icc] using hd)
  rcases le_total x t with hxt|htx
  · have hh := hm x hx t ht hxt
    rw [hz,sub_zero] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr hxt)]
    nlinarith [le_abs_self (f t)]
  · have hh := hm t ht x hx htx
    rw [hz,zero_sub] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr htx)]
    exact hh.trans (neg_le_abs _)

theorem stability_of_positive_derivative {fn:ℕ→ℝ→ℝ} {f:ℝ→ℝ} {a b t m:ℝ}
    (hfn:∀n,ContDiff ℝ 1 (fn n)) (hf:ContDiff ℝ 1 f) (ht:t∈Ioo a b)
    (hz:f t=0) (hm:0<m) (hd:∀x∈Ioo a b,m≤deriv f x)
    (hF:TendstoUniformlyOn fn f atTop (Icc a b))
    (hD:TendstoUniformlyOn (fun n↦deriv (fn n)) (deriv f) atTop (Icc a b)) :
    (∀ᶠn in atTop,∃!s:ℝ,s∈Icc a b ∧ fn n s=0) ∧
      ∀r:ℕ→ℝ,(∀ᶠn in atTop,r n∈Icc a b ∧ fn n (r n)=0) → Tendsto r atTop (𝓝 t) := by
  have hab:a<b:=ht.1.trans ht.2
  have hmono:StrictMonoOn f (Icc a b):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
    (by simpa only [interior_Icc] using (fun x hx↦hm.trans_le (hd x hx)))
  have ha:f a<0:=by simpa only [hz] using hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) ht.1
  have hb:0<f b:=by simpa only [hz] using hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab.le) ht.2
  have hnear:=Metric.tendstoUniformlyOn_iff.mp hD (m/2) (by positivity)
  have hderiv:∀ᶠn in atTop,∀x∈Ioo a b,m/2≤deriv (fn n) x:=by
    filter_upwards [hnear] with n hn
    intro x hx
    have hh:=hn x (Ioo_subset_Icc_self hx)
    rw [Real.dist_eq] at hh
    have hl:= (abs_lt.mp hh).2
    linarith [hd x hx]
  have hleft:∀ᶠn in atTop,fn n a<0:=(hF.tendsto_at (left_mem_Icc.mpr hab.le)).eventually (gt_mem_nhds ha)
  have hright:∀ᶠn in atTop,0<fn n b:=(hF.tendsto_at (right_mem_Icc.mpr hab.le)).eventually (lt_mem_nhds hb)
  refine ⟨?_,?_⟩
  · filter_upwards [hderiv,hleft,hright] with n hdn hln hrn
    exact unique_zero hab (hfn n).continuous.continuousOn (fun x hx↦(half_pos hm).trans_le (hdn x hx)) hln hrn
  · intro r hr
    have hvalue:Tendsto (fun n↦|fn n t|/(m/2)) atTop (𝓝 0):=by
      have hh: Tendsto (fun n↦fn n t) atTop (𝓝 0):=by
        simpa only [hz] using hF.tendsto_at (Ioo_subset_Icc_self ht)
      simpa only [abs_zero,zero_div] using hh.abs.div_const (m/2)
    have hbound:∀ᶠn in atTop,dist (r n) t≤|fn n t|/(m/2):=by
      filter_upwards [hderiv,hr] with n hdn hrn
      have hh:=root_distance_le (hfn n).continuous.continuousOn hdn
        ((hfn n).differentiable (by norm_num)).differentiableOn hrn.1 (Ioo_subset_Icc_self ht) hrn.2
      rw [le_div_iff₀ (half_pos hm),Real.dist_eq]
      nlinarith only [hh]
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall (fun n↦dist_nonneg)) hbound hvalue

/-- Positive transversality gives an actual neighborhood of persistent unique roots. -/
theorem of_deriv_pos {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hfn : ∀ n, ContDiff ℝ 1 (fn n)) (hf : ContDiff ℝ 1 f)
    (ht : t ∈ Ioo a b) (hz : f t = 0) (hd : 0 < deriv f t)
    (hF : TendstoUniformlyOn fn f atTop (Icc a b))
    (hD : TendstoUniformlyOn (fun n ↦ deriv (fn n)) (deriv f) atTop (Icc a b)) :
    ∃ l u : ℝ, a < l ∧ l < t ∧ t < u ∧ u < b ∧
      (∀ᶠ n in atTop, ∃! s : ℝ, s ∈ Icc l u ∧ fn n s = 0) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, r n ∈ Icc l u ∧ fn n (r n) = 0) →
        Tendsto r atTop (𝓝 t) := by
  have hnear : {x : ℝ | deriv f t / 2 < deriv f x} ∈ 𝓝 t :=
    hf.continuous_deriv_one.continuousAt (lt_mem_nhds (by linarith : deriv f t / 2 < deriv f t))
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds ht) hnear)
  let l := t - e / 2
  let u := t + e / 2
  have hsub : Icc l u ⊆ ball t e := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [l, u] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hlu : l ≤ u := by dsimp only [l, u]; linarith
  have hl := hball (hsub (left_mem_Icc.mpr hlu))
  have hu := hball (hsub (right_mem_Icc.mpr hlu))
  have hsmall : Icc l u ⊆ Icc a b := fun x hx ↦ Ioo_subset_Icc_self (hball (hsub hx)).1
  have htl : l < t := by dsimp only [l]; linarith
  have htu : t < u := by dsimp only [u]; linarith
  obtain ⟨hroots, hconv⟩ := stability_of_positive_derivative hfn hf ⟨htl, htu⟩ hz
    (half_pos hd) (fun x hx ↦ (hball (hsub (Ioo_subset_Icc_self hx))).2.le)
    (hF.mono hsmall) (hD.mono hsmall)
  exact ⟨l, u, hl.1.1, htl, htu, hu.1.2, hroots, hconv⟩

/-- Both orientations of a genuine nonzero derivative give persistent roots. -/
theorem of_deriv_ne_zero {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hfn : ∀ n, ContDiff ℝ 1 (fn n)) (hf : ContDiff ℝ 1 f)
    (ht : t ∈ Ioo a b) (hz : f t = 0) (hd : deriv f t ≠ 0)
    (hF : TendstoUniformlyOn fn f atTop (Icc a b))
    (hD : TendstoUniformlyOn (fun n ↦ deriv (fn n)) (deriv f) atTop (Icc a b)) :
    ∃ l u : ℝ, a < l ∧ l < t ∧ t < u ∧ u < b ∧
      (∀ᶠ n in atTop, ∃! s : ℝ, s ∈ Icc l u ∧ fn n s = 0) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop, r n ∈ Icc l u ∧ fn n (r n) = 0) →
        Tendsto r atTop (𝓝 t) := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have neg_convergence {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
        (h : TendstoUniformlyOn F g atTop (Icc a b)) :
        TendstoUniformlyOn (fun n x ↦ -F n x) (fun x ↦ -g x) atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro e he
      filter_upwards [h e he] with n hnext
      intro x hx
      simpa only [dist_neg_neg] using hnext x hx
    have hnegD : TendstoUniformlyOn (fun n ↦ deriv (fun x ↦ -fn n x))
        (deriv (fun x ↦ -f x)) atTop (Icc a b) := by
      simpa only [deriv.fun_neg'] using neg_convergence hD
    have hneg := of_deriv_pos (fun n ↦ (hfn n).neg) hf.neg ht
      (by simp only [hz, neg_zero]) (by simpa only [deriv.fun_neg] using neg_pos.mpr hn)
      (neg_convergence hF) hnegD
    simpa only [neg_eq_zero] using hneg
  · exact of_deriv_pos hfn hf ht hz hp hF hD

end EulerLean.TransverseCrossing
