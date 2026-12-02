import EulerLean.Vortex.BranchInvariant
import EulerLean.Vortex.OutgoingGrowth
import Mathlib.Topology.Connected.Clopen

/-!
# Global forward existence on the positive outgoing branch

Source: Proposition 2.2, PDF pages 14–15. Compatible finite trajectories are
glued using actual local uniqueness of the collision-free isolated field.
The right endpoints of their intervals cannot have a finite supremum, by the
proved branch invariance and finite-endpoint extension. No maximal-flow
existence theorem or global smoothness of the singular field is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace EulerLean.Vortex.GlobalOutgoing

open Intrinsic

/-- Actual local uniqueness propagates across any connected open time set. -/
theorem solution_eqOn {s : Set ℝ} {f g : ℝ → VortexState} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hf : ∀ t ∈ s, HasDerivAt f (isolatedField (f t)) t)
    (hg : ∀ t ∈ s, HasDerivAt g (isolatedField (g t)) t)
    (hfree : ∀ t ∈ s, f t ∈ collisionFree) (hbase : f t₀ = g t₀) :
    EqOn f g s := by
  let e : Set ℝ := {t | t ∈ s ∧ f t = g t}
  let n : Set ℝ := {t | t ∈ s ∧ f t ≠ g t}
  have he : IsOpen e := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hst : ∀ᶠ v in 𝓝 t, v ∈ s := hs.mem_nhds ht.1
    have heq := isolatedField_local_unique (hfree t ht.1) rfl ht.2.symm
      (hst.mono fun v hv => hf v hv) (hst.mono fun v hv => hg v hv)
    exact hst.and heq
  have hn : IsOpen n := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hst : ∀ᶠ v in 𝓝 t, v ∈ s := hs.mem_nhds ht.1
    have hne := ((hf t ht.1).continuousAt.sub (hg t ht.1).continuousAt).eventually_ne
      (sub_ne_zero.mpr ht.2)
    exact hst.and (hne.mono fun v hv => sub_ne_zero.mp hv)
  have hdis : Disjoint e n := disjoint_left.mpr fun _ he hn => hn.2 he.2
  have hcover : s ⊆ e ∪ n := by
    intro t ht
    by_cases heq : f t = g t
    · exact Or.inl ⟨ht, heq⟩
    · exact Or.inr ⟨ht, heq⟩
  have hsub := hsc.subset_left_of_subset_union he hn hdis hcover
    (show (s ∩ e).Nonempty from ⟨t₀, ht₀, ht₀, hbase⟩)
  exact fun t ht => (hsub ht).2

/-- A family of actual finite trajectories with a common initial state and
fixed left endpoint has a single compatible union trajectory. -/
theorem glue_family {ι : Type*} [Nonempty ι] {a : ℝ} {b : ι → ℝ}
    {f : ι → ℝ → VortexState} {x : VortexState}
    (ha : a < 0) (hb : ∀ i, 0 < b i) (hf₀ : ∀ i, f i 0 = x)
    (hf : ∀ i t, t ∈ Ioo a (b i) →
      f i t ∈ collisionFree ∧ HasDerivAt (f i) (isolatedField (f i t)) t) :
    ∃ u : ℝ → VortexState, u 0 = x ∧
      (∀ i, EqOn u (f i) (Ioo a (b i))) ∧
        ∀ t, (∃ i, t ∈ Ioo a (b i)) →
          u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t := by
  classical
  have hagree (i j : ι) : EqOn (f i) (f j) (Ioo a (min (b i) (b j))) := by
    have hsubi : Ioo a (min (b i) (b j)) ⊆ Ioo a (b i) :=
      fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hsubj : Ioo a (min (b i) (b j)) ⊆ Ioo a (b j) :=
      fun t ht => ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    exact solution_eqOn isOpen_Ioo isPreconnected_Ioo ⟨ha, lt_min (hb i) (hb j)⟩
      (fun t ht => (hf i t (hsubi ht)).2) (fun t ht => (hf j t (hsubj ht)).2)
      (fun t ht => (hf i t (hsubi ht)).1) ((hf₀ i).trans (hf₀ j).symm)
  let u : ℝ → VortexState := fun t =>
    if ht : ∃ i, t ∈ Ioo a (b i) then f (Classical.choose ht) t else x
  have hueq (i : ι) (t : ℝ) (ht : t ∈ Ioo a (b i)) : u t = f i t := by
    have hex : ∃ j, t ∈ Ioo a (b j) := ⟨i, ht⟩
    rw [show u t = f (Classical.choose hex) t by simp only [u, dif_pos hex]]
    exact hagree (Classical.choose hex) i
      ⟨ht.1, lt_min (Classical.choose_spec hex).2 ht.2⟩
  refine ⟨u, ?_, hueq, ?_⟩
  · let i : ι := Classical.choice inferInstance
    exact (hueq i 0 ⟨ha, hb i⟩).trans (hf₀ i)
  · intro t ht
    obtain ⟨i, hi⟩ := ht
    have heq : u =ᶠ[𝓝 t] f i :=
      (show ∀ᶠ v in 𝓝 t, v ∈ Ioo a (b i) from isOpen_Ioo.mem_nhds hi).mono
        fun v hv => hueq i v hv
    exact ⟨hueq i t hi ▸ (hf i t hi).1,
      ((hf i t hi).2.congr_of_eventuallyEq heq).congr_deriv (by rw [hueq i t hi])⟩

/-- Every genuine collision-free positive-branch state has an actual global
forward isolated evolution. A small negative-time neighborhood is retained,
so the derivative at time zero is an ordinary two-sided derivative. -/
theorem exists_global_forward {x : VortexState} (hx : x ∈ collisionFree)
    (hA : A x.1 x.2 = 1) (hV : ActualSaddle.V x.1 x.2 = 0)
    (hU : 0 < ActualSaddle.U x.1 x.2) (hC : 0 < C x.1 x.2) :
    ∃ ε > 0, ∃ u : ℝ → VortexState, u 0 = x ∧
      ∀ t ∈ Ioi (-ε), u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t ∧
        A (u t).1 (u t).2 = 1 ∧ ActualSaddle.V (u t).1 (u t).2 = 0 ∧
          0 < ActualSaddle.U (u t).1 (u t).2 ∧ 1 < R (u t).1 (u t).2 ∧
            0 < C (u t).1 (u t).2 ∧ ActualSaddle.E (u t).1 (u t).2 = 2 := by
  classical
  obtain ⟨f₀, hf₀, ε, hε, hf⟩ := isolatedField_exists_local_solution hx 0
  simp only [zero_sub, zero_add] at hf
  let B : Set ℝ := {b | 0 < b ∧ ∃ f : ℝ → VortexState, f 0 = x ∧
    ∀ t ∈ Ioo (-ε) b, f t ∈ collisionFree ∧ HasDerivAt f (isolatedField (f t)) t}
  have hεB : ε ∈ B := ⟨hε, f₀, hf₀, hf⟩
  have hBne : B.Nonempty := ⟨ε, hεB⟩
  let : Nonempty B := ⟨⟨ε, hεB⟩⟩
  let f : B → ℝ → VortexState := fun b => Classical.choose b.property.2
  have hfprop (b : B) : f b 0 = x ∧ ∀ t ∈ Ioo (-ε) (b : ℝ),
      f b t ∈ collisionFree ∧ HasDerivAt (f b) (isolatedField (f b t)) t :=
    Classical.choose_spec b.property.2
  obtain ⟨u, hu₀, _, hu⟩ := glue_family (neg_neg_of_pos hε)
    (fun b : B => b.property.1) (fun b => (hfprop b).1)
    (fun b t ht => (hfprop b).2 t ht)
  have hunbounded : ¬ BddAbove B := by
    intro hbounded
    have hsup : 0 < sSup B := hε.trans_le (le_csSup hbounded hεB)
    have hdom (t : ℝ) (ht : t ∈ Ioo (-ε) (sSup B)) :
        ∃ b : B, t ∈ Ioo (-ε) (b : ℝ) := by
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hBne ht.2
      exact ⟨⟨b, hb⟩, ht.1, htb⟩
    have hzero : (0 : ℝ) ∈ Ioo (-ε) (sSup B) := ⟨neg_neg_of_pos hε, hsup⟩
    obtain ⟨c, hc, v, hveq, hv⟩ := BranchInvariant.exists_right_extension hzero
      (fun t ht => (hu t (hdom t ht)).2) (fun t ht => (hu t (hdom t ht)).1)
      (by simpa only [hu₀] using hA) (by simpa only [hu₀] using hV)
      (by simpa only [hu₀] using hU) (by simpa only [hu₀] using hC)
    have hcB : c ∈ B := ⟨hsup.trans hc, v, (hveq 0 hzero).trans hu₀,
      fun t ht => ⟨(hv t ht).1, (hv t ht).2.1⟩⟩
    exact (not_lt_of_ge (le_csSup hbounded hcB)) hc
  have hfull (t : ℝ) (ht : t ∈ Ioi (-ε)) :
      u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t := by
    obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hunbounded t
    exact hu t ⟨⟨b, hb⟩, ht, htb⟩
  have hb := BranchInvariant.positive_branch_state isOpen_Ioi isPreconnected_Ioi
    (show (0 : ℝ) ∈ Ioi (-ε) from neg_neg_of_pos hε)
    (fun t ht => (hfull t ht).2) (fun t ht => (hfull t ht).1)
    (by simpa only [hu₀] using hA) (by simpa only [hu₀] using hV)
    (by simpa only [hu₀] using hU) (by simpa only [hu₀] using hC)
  exact ⟨ε, hε, u, hu₀, fun t ht => ⟨(hfull t ht).1, (hfull t ht).2, hb t ht⟩⟩

/-- Before any prescribed larger section, the true radial speed has an
explicit positive lower bound. This applies also to the small region R<2. -/
theorem g_lower_bound {r r₀ r₁ : ℝ} (hr₀ : 1 < r₀) (hlo : r₀ ≤ r) (hhi : r ≤ r₁) :
    2 * (r₀ - 1) / r₁ ^ 2 ≤ Outgoing.g r := by
  have hr : 0 < r := by linarith
  have hr₁ : 0 < r₁ := hr.trans_le hhi
  have hS : 1 ≤ Real.sqrt (1 + r ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  have hC : 1 ≤ Real.sqrt (2 * r - 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hnum : 2 * (r₀ - 1) ≤
      2 * Real.sqrt (1 + r ^ 2) * (r - 1) * Real.sqrt (2 * r - 1) := by
    calc
      2 * (r₀ - 1) ≤ 2 * (r - 1) := by linarith
      _ ≤ 2 * Real.sqrt (1 + r ^ 2) * (r - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 * Real.sqrt (1 + r ^ 2) * (r - 1) * Real.sqrt (2 * r - 1) :=
        le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)) hC
  calc
    2 * (r₀ - 1) / r₁ ^ 2 ≤ 2 * (r₀ - 1) / r ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hr)
        ((sq_le_sq₀ hr.le hr₁.le).mpr hhi)
    _ ≤ Outgoing.g r := div_le_div_of_nonneg_right hnum (sq_nonneg r)

/-- Every global forward solution of the exact radial equation is strictly
increasing throughout R>1. -/
theorem radius_strictMonoOn {r : ℝ → ℝ}
    (hode : ∀ t ∈ Ici 0, HasDerivAt r (Outgoing.g (r t)) t)
    (hr : ∀ t ∈ Ici 0, 1 < r t) : StrictMonoOn r (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hode t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(hode t (interior_subset ht)).deriv]
  exact Outgoing.g_pos (hr t (interior_subset ht))

/-- A global radial solution cannot remain below any larger finite section.
The proof uses the positive speed on [R(0),r₁], before invoking far-field growth. -/
theorem exists_radius_gt {r : ℝ → ℝ} {r₁ : ℝ}
    (hode : ∀ t ∈ Ici 0, HasDerivAt r (Outgoing.g (r t)) t)
    (hr : ∀ t ∈ Ici 0, 1 < r t) (hr₁ : r 0 < r₁) :
    ∃ t ∈ Ici 0, r₁ < r t := by
  by_contra h
  push Not at h
  have hmono := (radius_strictMonoOn hode hr).monotoneOn
  have hzero : (0 : ℝ) ∈ Ici 0 := by simp
  let m : ℝ := 2 * (r 0 - 1) / r₁ ^ 2
  have hm : 0 < m := div_pos (by linarith [hr 0 hzero])
    (sq_pos_of_pos (by linarith [hr 0 hzero]))
  let T : ℝ := (r₁ - r 0 + 1) / m
  have hT : 0 ≤ T := (div_pos (by linarith) hm).le
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) := hode t ht.1
  have hlo : ∀ t ∈ interior (Icc 0 T), m ≤ deriv r t := by
    intro t ht
    have ht₀ : 0 ≤ t := (interior_subset ht).1
    rw [(hode t ht₀).deriv]
    exact g_lower_bound (hr 0 hzero) (hmono hzero ht₀ ht₀) (h t ht₀)
  have hl := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    hlo 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have hprod : m * T = r₁ - r 0 + 1 := by dsimp only [T]; field_simp [ne_of_gt hm]
  have hbound := h T hT
  rw [sub_zero, hprod] at hl
  linarith

/-- Every larger prescribed section is crossed once at a positive finite
time, with the true positive derivative: the crossing is transverse. -/
theorem section_crossing {r : ℝ → ℝ} {r₁ : ℝ}
    (hode : ∀ t ∈ Ici 0, HasDerivAt r (Outgoing.g (r t)) t)
    (hr : ∀ t ∈ Ici 0, 1 < r t) (hr₁ : r 0 < r₁) :
    ∃ t > 0, r t = r₁ ∧ HasDerivAt r (Outgoing.g r₁) t ∧ 0 < Outgoing.g r₁ ∧
      ∀ s ∈ Ici 0, r s = r₁ → s = t := by
  obtain ⟨T, hT, hlarge⟩ := exists_radius_gt hode hr hr₁
  have hc : ContinuousOn r (Icc 0 T) :=
    fun t ht => (hode t ht.1).continuousAt.continuousWithinAt
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hT hc ⟨hr₁.le, hlarge.le⟩
  have htpos : 0 < t := by
    by_contra hn
    have htzero : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    rw [htzero] at heq
    exact hr₁.ne heq
  refine ⟨t, htpos, heq, ?_, Outgoing.g_pos ((hr 0 (by simp)).trans hr₁), ?_⟩
  · simpa only [heq] using hode t ht.1
  · intro s hs hsr
    exact (radius_strictMonoOn hode hr).injOn hs ht.1 (hsr.trans heq.symm)

/-- The exact radial equation also forces divergence of the forward radius. -/
theorem radius_tendsto_atTop {r : ℝ → ℝ}
    (hode : ∀ t ∈ Ici 0, HasDerivAt r (Outgoing.g (r t)) t)
    (hr : ∀ t ∈ Ici 0, 1 < r t) : Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hsection : r 0 < max (r 0 + 1) M := by
    have := le_max_left (r 0 + 1) M
    linarith
  obtain ⟨T, hT, hlarge⟩ := exists_radius_gt hode hr hsection
  refine eventually_atTop.2 ⟨T, fun t ht => ?_⟩
  exact (le_max_right _ _).trans
    (hlarge.le.trans ((radius_strictMonoOn hode hr).monotoneOn hT (hT.trans ht) ht))

/-- The reduced radial law and its positive speed follow from actual complex
paths and initial branch data; they are not additional evolution hypotheses. -/
theorem actual_radial_equation {s : Set ℝ} {u : ℝ → VortexState} {t₀ : ℝ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hu : ∀ t ∈ s, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ s, u t ∈ collisionFree)
    (hA₀ : A (u t₀).1 (u t₀).2 = 1) (hV₀ : ActualSaddle.V (u t₀).1 (u t₀).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u t₀).1 (u t₀).2)
    (hC₀ : 0 < C (u t₀).1 (u t₀).2) :
    ∀ t ∈ s, HasDerivAt (fun v => R (u v).1 (u v).2)
      (Outgoing.g (R (u t).1 (u t).2)) t ∧
        0 < Outgoing.g (R (u t).1 (u t).2) ∧ 1 < R (u t).1 (u t).2 := by
  have hb := BranchInvariant.positive_branch_state hs hsc ht₀ hu hfree hA₀ hV₀ hU₀ hC₀
  intro t ht
  obtain ⟨hAt, hVt, _, hRt, hCt, _⟩ := hb t ht
  have hz : HasDerivAt (fun v => (u v).1) (positiveVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using
      (hu t ht).hasFDerivAt.fst.hasDerivAt
  have hw : HasDerivAt (fun v => (u v).2) (negativeVelocity (u t).1 (u t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using
      (hu t ht).hasFDerivAt.snd.hasDerivAt
  exact ⟨Outgoing.hasDerivAt_R hz hw (hfree t ht).1 (hfree t ht).2.1
    (hfree t ht).2.2.1 (hfree t ht).2.2.2 hAt hVt hCt, Outgoing.g_pos hRt, hRt⟩

/-- The global-orbit and transverse-section assertions of Proposition 2.2 for
the exact reconstructed source data, with arbitrary fixed common rotation θ.
The limiting neutral-pair velocities and neighborhood exit map are separate
assertions and are not part of this theorem. -/
theorem exists_source_orbit (h θ : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16) :
    ∃ ε > 0, ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ioi (-ε), u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t ∧
        A (u t).1 (u t).2 = 1 ∧ ActualSaddle.V (u t).1 (u t).2 = 0 ∧
          0 < ActualSaddle.U (u t).1 (u t).2 ∧ 1 < R (u t).1 (u t).2 ∧
            0 < C (u t).1 (u t).2 ∧ ActualSaddle.E (u t).1 (u t).2 = 2) ∧
      R (u 0).1 (u 0).2 = Outgoing.initialRadius h ∧
      (∀ t ∈ Ici 0, HasDerivAt (fun v => R (u v).1 (u v).2)
        (Outgoing.g (R (u t).1 (u t).2)) t) ∧
      StrictMonoOn (fun t => R (u t).1 (u t).2) (Ici 0) ∧
      Tendsto (fun t => R (u t).1 (u t).2) atTop atTop ∧
      ∀ r₁ > Outgoing.initialRadius h, ∃ t > 0, R (u t).1 (u t).2 = r₁ ∧
        HasDerivAt (fun v => R (u v).1 (u v).2) (Outgoing.g r₁) t ∧ 0 < Outgoing.g r₁ ∧
          ∀ s ∈ Ici 0, R (u s).1 (u s).2 = r₁ → s = t := by
  have hx : Outgoing.initialState h θ ∈ collisionFree := Outgoing.initialState_collision_free h θ
  obtain ⟨hA, hV, hU, hC⟩ := Outgoing.initialState_on_branch h θ hh hhsmall
  obtain ⟨ε, hε, u, hu₀, hu⟩ := exists_global_forward hx hA hV (by rw [hU]; exact hh) hC
  have hzero : (0 : ℝ) ∈ Ioi (-ε) := neg_neg_of_pos hε
  have hradius := actual_radial_equation isOpen_Ioi isPreconnected_Ioi hzero
    (fun t ht => (hu t ht).2.1) (fun t ht => (hu t ht).1)
    (by simpa only [hu₀] using hA) (by simpa only [hu₀] using hV)
    (by simpa only [hu₀] using (show 0 < ActualSaddle.U (Outgoing.initialState h θ).1
      (Outgoing.initialState h θ).2 from by rw [hU]; exact hh))
    (by simpa only [hu₀] using hC)
  have htime (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Ioi (-ε) := hzero.trans_le ht
  have hd := fun t ht => (hradius t (htime t ht)).1
  have hr := fun t ht => (hradius t (htime t ht)).2.2
  have hinit : R (u 0).1 (u 0).2 = Outgoing.initialRadius h := by
    rw [hu₀, Outgoing.initialState_radius]
  refine ⟨ε, hε, u, hu₀, hu, hinit, hd, radius_strictMonoOn hd hr,
    radius_tendsto_atTop hd hr, ?_⟩
  intro r₁ hr₁
  exact section_crossing hd hr (by rw [hinit]; exact hr₁)

end EulerLean.Vortex.GlobalOutgoing
