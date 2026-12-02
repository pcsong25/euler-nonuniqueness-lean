import EulerLean.Vortex.GlobalOutgoing

/-!
# Exact outgoing section passage time

Source: Proposition2.2, PDF p.14. The positive radial ODE yields the actual
finite passage-time integral. No section crossing is assumed by the final
source-facing theorem: it uses the already constructed global source orbit.
-/

noncomputable section

namespace EulerLean.Vortex.GlobalOutgoing

open Set MeasureTheory Filter
open scoped Topology

/-- The exact source integrand, with the manuscript's time normalization. -/
def passageIntegrand (r : ℝ) : ℝ :=
  r ^ 2 / (2 * Real.sqrt (1 + r ^ 2) * (r - 1) * Real.sqrt (2 * r - 1))

theorem passageIntegrand_eq_inv_g (r : ℝ) : passageIntegrand r = (Outgoing.g r)⁻¹ := by
  unfold passageIntegrand Outgoing.g
  simp only [inv_div]

theorem continuousOn_passageIntegrand : ContinuousOn passageIntegrand (Ioi 1) := by
  intro r hr
  have hpos : 0 < 2 * Real.sqrt (1 + r ^ 2) * (r - 1) * Real.sqrt (2 * r - 1) := by
    have hr' : 1 < r := hr
    have hc : 0 < 2 * r - 1 := by linarith
    positivity
  apply ContinuousAt.continuousWithinAt
  unfold passageIntegrand
  fun_prop (disch := exact ne_of_gt hpos)

/-- The primitive is differentiated on the actual positive radial branch. -/
theorem hasDerivAt_passagePrimitive {r₀ r : ℝ} (hr₀ : 1 < r₀) (hr : 1 < r) :
    HasDerivAt (fun R => ∫ v in r₀..R, passageIntegrand v) (passageIntegrand r) r := by
  have hsub : uIcc r₀ r ⊆ Ioi (1 : ℝ) :=
    isPreconnected_Ioi.ordConnected.uIcc_subset hr₀ hr
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_passageIntegrand.mono hsub).intervalIntegrable)
    (continuousOn_passageIntegrand.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    ((continuousOn_passageIntegrand r hr).continuousAt (isOpen_Ioi.mem_nhds hr))

/-- Actual differentiation and FTC identify the elapsed time, rather than only
showing that the section is crossed. -/
theorem passage_time_eq_integral {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ t ∈ Icc (0 : ℝ) T, 1 < r t)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt r (Outgoing.g (r t)) t) :
    (∫ R in r 0..r T, passageIntegrand R) = T := by
  have h₀ := hr 0 ⟨le_rfl, hT⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivAt (fun s => ∫ R in r 0..r s, passageIntegrand R) 1 t := by
    have h := (hasDerivAt_passagePrimitive h₀ (hr t ht)).comp t (hode t ht)
    apply h.congr_deriv
    rw [passageIntegrand_eq_inv_g, inv_mul_cancel₀ (Outgoing.g_pos (hr t ht)).ne']
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le hT] using ht))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 T)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_same] using h.symm

/-- The source-facing orbit and every passage time are constructed from the
original data; no future section crossing is an input. -/
theorem exists_source_orbit_with_passage (h θ : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16) :
    ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      ∀ Rout > Outgoing.initialRadius h, ∃ T > 0,
        Intrinsic.R (u T).1 (u T).2 = Rout ∧
        T = ∫ R in Outgoing.initialRadius h..Rout, passageIntegrand R ∧
        HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2) (Outgoing.g Rout) T ∧
        0 < Outgoing.g Rout ∧
        ∀ s ∈ Ici 0, Intrinsic.R (u s).1 (u s).2 = Rout → s = T := by
  obtain ⟨ε, hε, u, hu₀, hu, hr₀, hradial, _, _, hsections⟩ := exists_source_orbit h θ hh hhsmall
  have htime (t : ℝ) (ht : 0 ≤ t) : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
  refine ⟨u, hu₀, ?_, ?_⟩
  · intro t ht
    exact ⟨(hu t (htime t ht)).1, (hu t (htime t ht)).2.1⟩
  · intro Rout hRout
    obtain ⟨T, hT, hRT, hDT, hg, huniq⟩ := hsections Rout hRout
    have hpass := passage_time_eq_integral hT.le
      (fun t ht => (hu t (htime t ht.1)).2.2.2.2.2.1)
      (fun t ht => hradial t ht.1)
    rw [hr₀, hRT] at hpass
    exact ⟨T, hT, hRT, hpass.symm, hDT, hg, huniq⟩

end EulerLean.Vortex.GlobalOutgoing
