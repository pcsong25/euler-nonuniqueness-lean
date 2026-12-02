import EulerLean.Vortex.PassageTime
import EulerLean.Vortex.ExitMap

/-!
# Proposition 2.2: the outgoing branch and its section neighborhood

Source: arXiv:2610.40553v1, PDF pp.14–16, (2.9)–(2.15).
The original h,θ orbit is chosen before any outgoing section. Every passage
time, shifted asymptotic expansion and neighborhood map below uses that same
orbit. The explicit admissible threshold is K≥1024; the neighborhood radius
1/4096 and Lipschitz constant 144 are independent of subsequent scale choices.

The three conclusion definitions are transparent propositions, constructed
by the theorem at the end. In the neighborhood only the initial state is
centered. The general four-vortex evolution is the actual full-space field.
The configuration norm in the Lipschitz estimate is its finite Pi norm,
i.e. the source's maximum of the four Euclidean coordinate distances.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EulerLean.Vortex

open OutgoingAsymptotics

/-- The source's convergent integral definitions (2.9), quantitative
asymptotics (2.10), and linear escape after the fixed outgoing section. -/
def Proposition22SectionAsymptotics (v : ℝ → VortexState) (K : ℝ) : Prop :=
  let dInf := vector v 0 + ∫ t in Ioi 0, vectorVelocity v t
  let eout := -kernel dInf
  let mInf := midpoint v 0 + ∫ t in Ioi 0, midpointVelocity v t - eout
  (∀ t ∈ Ici 0,
    HasDerivAt (vector v) (vectorVelocity v t) t ∧
    HasDerivAt (midpoint v) (midpointVelocity v t) t) ∧
  (∀ t ∈ Ici 0,
    let y := fun s => ConfigurationField.centralState (v s).1 (v s).2
    y t ∈ ConfigurationField.collisionFree ∧
    HasDerivAt y (ConfigurationField.field (y t)) t ∧
    GeneralPairs.d₁ (y t) = vector v t ∧ GeneralPairs.d₂ (y t) = -vector v t ∧
    GeneralPairs.m₁ (y t) = midpoint v t ∧ GeneralPairs.m₂ (y t) = -midpoint v t) ∧
  IntegrableOn (vectorVelocity v) (Ioi 0) ∧
  IntegrableOn (fun t => midpointVelocity v t - eout) (Ioi 0) ∧
  Tendsto (vector v) atTop (𝓝 dInf) ∧
  Tendsto (fun t => midpoint v t - t • eout) atTop (𝓝 mInf) ∧
  ‖dInf‖ = 1 ∧ ‖eout‖ = 1 ∧ dInf = perp eout ∧
  Tendsto (fun t => ‖vector v t‖) atTop (𝓝 1) ∧
  Tendsto (fun t => ‖midpoint v t‖) atTop atTop ∧
  Tendsto (midpointVelocity v) atTop (𝓝 eout) ∧
  Tendsto (fun t => -midpointVelocity v t) atTop (𝓝 (-eout)) ∧
  (∀ t ∈ Ici 0,
    ‖vector v t - perp eout‖ ≤ 256 / (K + t) ^ 2 ∧
    ‖midpoint v t - t • eout - mInf‖ ≤ 288 / (K + t) ∧
    ‖midpointVelocity v t - eout‖ ≤ 288 / (K + t) ^ 2) ∧
  ∀ t ∈ Ici 0,
    (K + t) / 2 ≤ Real.sqrt (Intrinsic.R (v t).1 (v t).2) ∧
    Real.sqrt (Intrinsic.R (v t).1 (v t).2) ≤ 3 * (K + t) ∧
    (K + t) / 4 ≤ ‖midpoint v t‖ ∧ ‖midpoint v t‖ ≤ 3 * (K + t) ∧
    1 ≤ ‖vector v t‖ ^ 2 ∧ ‖vector v t‖ ^ 2 ≤ 1 + 4 / (K + t) ^ 2 ∧
    ‖vectorVelocity v t‖ ≤ 512 / (K + t) ^ 3 ∧
    ‖midpointVelocity v t + kernel (vector v t)‖ ≤ 32 / (K + t) ^ 2

/-- The exact initially centered neighborhood (2.11), with actual forward
evolutions, nonzero limiting pair velocity, normalization, reference value
and Lipschitz bound. Nearby limiting speeds are not asserted to be one. -/
def Proposition22SectionNeighborhood (v : ℝ → VortexState) : Prop :=
  let ystar := ReferenceMargins.reference v
  let Oout := {x : ConfigurationField.Configuration |
    (∑ i : Fin 4, x i) = 0 ∧ ∀ i : Fin 4, ‖x i - ystar i‖ < 1 / 4096}
  (∑ i : Fin 4, ystar i) = 0 ∧ ystar ∈ Oout ∧
  ExitMap.exitDirection ystar = outDirection v ∧
  (∀ x ∈ Oout,
    ExitMap.IsForwardOrbit x (ExitMap.selectedOrbit x) ∧
    NeighborScattering.velocity₁ (ExitMap.selectedOrbit x) ≠ 0 ∧
    Tendsto (fun t => GeneralPairs.m₁ (ConfigurationField.field (ExitMap.selectedOrbit x t)))
      atTop (𝓝 (NeighborScattering.velocity₁ (ExitMap.selectedOrbit x))) ∧
    ExitMap.exitDirection x = NeighborScattering.velocity₁ (ExitMap.selectedOrbit x) /
      (‖NeighborScattering.velocity₁ (ExitMap.selectedOrbit x)‖ : ℂ) ∧
    ‖ExitMap.exitDirection x‖ = 1) ∧
  ∀ x ∈ Oout, ∀ y ∈ Oout,
    ‖ExitMap.exitDirection x - ExitMap.exitDirection y‖ ≤ 144 * ‖x - y‖

/-- All clauses of source Proposition 2.2, for the exact original data and
one orbit, including the unique transverse crossings and exact passage
integral. The existential orbit precedes every choice of outgoing section. -/
def Proposition22Conclusion (h θ : ℝ) : Prop :=
  let Rh := ((h + Real.sqrt (h ^ 2 + 16)) / 4) ^ 2
  ∃ ε > 0, ∃ u : ℝ → VortexState,
    u 0 = Outgoing.initialState h θ ∧ ActualSaddle.U (u 0).1 (u 0).2 = h ∧
    (∀ t ∈ Ioi (-ε), u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t ∧
      Intrinsic.A (u t).1 (u t).2 = 1 ∧ ActualSaddle.V (u t).1 (u t).2 = 0 ∧
      0 < ActualSaddle.U (u t).1 (u t).2 ∧ 1 < Intrinsic.R (u t).1 (u t).2 ∧
      0 < Intrinsic.C (u t).1 (u t).2 ∧ ActualSaddle.E (u t).1 (u t).2 = 2) ∧
    Intrinsic.R (u 0).1 (u 0).2 = Rh ∧
    (∀ t ∈ Ici 0, HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2)
      (Outgoing.g (Intrinsic.R (u t).1 (u t).2)) t) ∧
    StrictMonoOn (fun t => Intrinsic.R (u t).1 (u t).2) (Ici 0) ∧
    Tendsto (fun t => Intrinsic.R (u t).1 (u t).2) atTop atTop ∧
    (∀ Rout > Rh, ∃ T > 0,
      Intrinsic.R (u T).1 (u T).2 = Rout ∧
      T = ∫ R in Rh..Rout, GlobalOutgoing.passageIntegrand R ∧
      HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2) (Outgoing.g Rout) T ∧
      0 < Outgoing.g Rout ∧
      ∀ s ∈ Ici 0, Intrinsic.R (u s).1 (u s).2 = Rout → s = T) ∧
    ∀ K : ℝ, 1024 ≤ K → ∃ T > 0,
      Intrinsic.R (u T).1 (u T).2 = 8 * K ^ 2 ∧
      T = ∫ R in Rh..(8 * K ^ 2), GlobalOutgoing.passageIntegrand R ∧
      HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2) (Outgoing.g (8 * K ^ 2)) T ∧
      0 < Outgoing.g (8 * K ^ 2) ∧
      (∀ s ∈ Ici 0, Intrinsic.R (u s).1 (u s).2 = 8 * K ^ 2 → s = T) ∧
      (let v : ℝ → VortexState := fun s => u (T + s)
       Proposition22SectionAsymptotics v K ∧ Proposition22SectionNeighborhood v)

/-- The finite Pi norm is exactly a maximum of the four coordinate
distances, rather than a different metric in the source Lipschitz estimate. -/
theorem proposition22_configuration_distance_is_max (x y : ConfigurationField.Configuration) :
    IsGreatest (Set.range (fun i : Fin 4 => ‖x i - y i‖)) ‖x - y‖ := by
  exact IsGreatest.pi_norm (x - y)

theorem proposition22_central_pairs {v : ℝ → VortexState} {t : ℝ}
    (hv : HasDerivAt v (isolatedField (v t)) t) (hfree : v t ∈ collisionFree) :
    let y := fun s => ConfigurationField.centralState (v s).1 (v s).2
    y t ∈ ConfigurationField.collisionFree ∧
    HasDerivAt y (ConfigurationField.field (y t)) t ∧
    GeneralPairs.d₁ (y t) = vector v t ∧ GeneralPairs.d₂ (y t) = -vector v t ∧
    GeneralPairs.m₁ (y t) = midpoint v t ∧ GeneralPairs.m₂ (y t) = -midpoint v t := by
  have hz : HasDerivAt (fun s => (v s).1) (positiveVelocity (v t).1 (v t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hv.hasFDerivAt.fst.hasDerivAt
  have hw : HasDerivAt (fun s => (v s).2) (negativeVelocity (v t).1 (v t).2) t := by
    simpa [isolatedField, ContinuousLinearMap.comp_apply] using hv.hasFDerivAt.snd.hasDerivAt
  refine ⟨(ConfigurationField.centralState_mem_collisionFree_iff _ _).mpr hfree,
    ConfigurationField.hasDerivAt_centralState hz hw,
    ReferenceMargins.central_d₁ _ _, ReferenceMargins.central_d₂ _ _, ?_, ?_⟩
  · simp only [GeneralPairs.m₁, ConfigurationField.centralState_zero,
      ConfigurationField.centralState_two, OutgoingAsymptotics.midpoint, Outgoing.pairMidpoint]
  · simp only [GeneralPairs.m₂, ConfigurationField.centralState_one,
      ConfigurationField.centralState_three, OutgoingAsymptotics.midpoint, Outgoing.pairMidpoint]
    ring

theorem proposition22_section_asymptotics {v : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 1024 ≤ K)
    (hv : ∀ t ∈ Ioi a, HasDerivAt v (isolatedField (v t)) t)
    (hfree : ∀ t ∈ Ioi a, v t ∈ collisionFree)
    (hA : Intrinsic.A (v 0).1 (v 0).2 = 1)
    (hV : ActualSaddle.V (v 0).1 (v 0).2 = 0)
    (hU : 0 < ActualSaddle.U (v 0).1 (v 0).2)
    (hC : 0 < Intrinsic.C (v 0).1 (v 0).2)
    (hR : Intrinsic.R (v 0).1 (v 0).2 = 8 * K ^ 2) :
    Proposition22SectionAsymptotics v K := by
  have hK16 : 16 ≤ K := by linarith
  obtain ⟨hdint, hmint, hdlim, hmlim, hdunit, heunit, hperp, htail⟩ :=
    outgoing_asymptotics ha hK16 hv hfree hA hV hU hC hR
  have htime := time_estimates ha hK16 hv hfree hA hV hU hC hR
  have hmrate := (midpoint_asymptotics ha hK16 hv hfree hA hV hU hC hR).2.2.1
  have hdnorm : Tendsto (fun t => ‖vector v t‖) atTop (𝓝 1) := by
    simpa only [hdunit] using hdlim.norm
  have hmnorm : Tendsto (fun t => ‖midpoint v t‖) atTop atTop := by
    apply tendsto_atTop_mono' atTop
      (show (fun t : ℝ => (K + t) / 4) ≤ᶠ[atTop] fun t => ‖midpoint v t‖ from
        (eventually_ge_atTop 0).mono fun t ht => (htime t ht).2.2.1)
    exact (tendsto_atTop_add_const_left atTop K tendsto_id).atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hmvelocity : Tendsto (midpointVelocity v) atTop (𝓝 (outDirection v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hdec := (decay_tendsto_zero K (by norm_num : 0 < (2 : ℕ))).const_mul 288
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hdec)
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simpa only [mul_one_div] using hmrate t ht
  exact ⟨fun t ht => ⟨hasDerivAt_vector (hv t (ha.trans_le ht)),
      hasDerivAt_midpoint (hv t (ha.trans_le ht))⟩,
    fun t ht => proposition22_central_pairs (hv t (ha.trans_le ht)) (hfree t (ha.trans_le ht)),
    hdint, hmint, hdlim, hmlim, hdunit, heunit, hperp, hdnorm, hmnorm,
    hmvelocity, hmvelocity.neg,
    fun t ht => ⟨(htail t ht).1, (htail t ht).2, hmrate t ht⟩, htime⟩

theorem proposition22_section_neighborhood {v : ℝ → VortexState} {a K : ℝ}
    (ha : a < 0) (hK : 1024 ≤ K)
    (hv : ∀ t ∈ Ioi a, HasDerivAt v (isolatedField (v t)) t)
    (hfree : ∀ t ∈ Ioi a, v t ∈ collisionFree)
    (hA : Intrinsic.A (v 0).1 (v 0).2 = 1)
    (hV : ActualSaddle.V (v 0).1 (v 0).2 = 0)
    (hU : 0 < ActualSaddle.U (v 0).1 (v 0).2)
    (hC : 0 < Intrinsic.C (v 0).1 (v 0).2)
    (hR : Intrinsic.R (v 0).1 (v 0).2 = 8 * K ^ 2) :
    Proposition22SectionNeighborhood v := by
  obtain ⟨href, hnear, hlip⟩ := ExitMap.exit_map_on_reference ha hK hv hfree hA hV hU hC hR
  have hcenter : (∑ i : Fin 4, ReferenceMargins.reference v i) = 0 := by
    exact CenteredGeometry.points_sum 0 (v 0).1 (v 0).2
  refine ⟨hcenter, ⟨hcenter, ?_⟩, href, ?_, ?_⟩
  · intro i
    simp only [sub_self, norm_zero]
    norm_num
  · intro x hx
    obtain ⟨hactual, hnonzero, hlimit, hunit⟩ := hnear x hx.2
    exact ⟨hactual, hnonzero, hlimit, rfl, hunit⟩
  · intro x hx y hy
    exact hlip x y hx.2 hy.2

/-- The actual isolated field proves every source Proposition 2.2 clause.
The only assumptions are the source range of h; θ is an arbitrary common
rotation, and K is chosen later on this same orbit. -/
theorem proposition_2_2 (h θ : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16) :
    Proposition22Conclusion h θ := by
  obtain ⟨ε, hε, u, hu₀, hu, hr₀, hradial, hmono, hdiv, hsections⟩ :=
    GlobalOutgoing.exists_source_orbit h θ hh hhsmall
  have htime (t : ℝ) (ht : 0 ≤ t) : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
  have hcross (Rout : ℝ) (hRout : Outgoing.initialRadius h < Rout) :
      ∃ T > 0, Intrinsic.R (u T).1 (u T).2 = Rout ∧
        T = ∫ R in Outgoing.initialRadius h..Rout, GlobalOutgoing.passageIntegrand R ∧
        HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2) (Outgoing.g Rout) T ∧
        0 < Outgoing.g Rout ∧
        ∀ s ∈ Ici 0, Intrinsic.R (u s).1 (u s).2 = Rout → s = T := by
    obtain ⟨T, hT, hRT, hDT, hg, huniq⟩ := hsections Rout hRout
    have hpass := GlobalOutgoing.passage_time_eq_integral hT.le
      (fun t ht => (hu t (htime t ht.1)).2.2.2.2.2.1)
      (fun t ht => hradial t ht.1)
    rw [hr₀, hRT] at hpass
    exact ⟨T, hT, hRT, hpass.symm, hDT, hg, huniq⟩
  have hU₀ : ActualSaddle.U (u 0).1 (u 0).2 = h := by
    rw [hu₀]
    exact (Outgoing.initialState_on_branch h θ hh hhsmall).2.2.1
  refine ⟨ε, hε, u, hu₀, hU₀, hu, hr₀, hradial, hmono, hdiv, hcross, ?_⟩
  intro K hK
  have hsnonneg := Real.sqrt_nonneg (h ^ 2 + 16)
  have hsq := Real.sq_sqrt (show 0 ≤ h ^ 2 + 16 by positivity)
  have hsbound : Real.sqrt (h ^ 2 + 16) < 5 := by nlinarith
  have hsum : h + Real.sqrt (h ^ 2 + 16) < 8 := by linarith
  have hsum2 : (h + Real.sqrt (h ^ 2 + 16)) ^ 2 < 64 := by
    nlinarith only [(sq_lt_sq₀ (show 0 ≤ h + Real.sqrt (h ^ 2 + 16) by positivity)
      (show (0 : ℝ) ≤ 8 by norm_num)).mpr hsum]
  have hRh : Outgoing.initialRadius h < 4 := by unfold Outgoing.initialRadius; nlinarith
  have hrout : Outgoing.initialRadius h < 8 * K ^ 2 := by nlinarith
  obtain ⟨T, hT, hRT, hpass, hDT, hg, huniq⟩ := hcross (8 * K ^ 2) hrout
  let a : ℝ := -ε - T
  let v : ℝ → VortexState := fun s => u (T + s)
  have ha : a < 0 := by dsimp only [a]; linarith
  have hshift (s : ℝ) (hs : s ∈ Ioi a) : T + s ∈ Ioi (-ε) := by
    change a < s at hs
    dsimp only [a] at hs
    change -ε < T + s
    linarith
  have hv (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt v (isolatedField (v s)) s := by
    have hd := (hu (T + s) (hshift s hs)).2.1.scomp s ((hasDerivAt_id s).const_add T)
    simpa only [v, Function.comp_def, id_eq, one_smul] using hd
  have hvfree (s : ℝ) (hs : s ∈ Ioi a) : v s ∈ collisionFree :=
    (hu (T + s) (hshift s hs)).1
  have hTT : T ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans hT
  obtain ⟨_, _, hAt, hVt, hUt, _, hCt, _⟩ := hu T hTT
  have hAv : Intrinsic.A (v 0).1 (v 0).2 = 1 := by simpa only [v, add_zero] using hAt
  have hVv : ActualSaddle.V (v 0).1 (v 0).2 = 0 := by simpa only [v, add_zero] using hVt
  have hUv : 0 < ActualSaddle.U (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hUt
  have hCv : 0 < Intrinsic.C (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hCt
  have hRv : Intrinsic.R (v 0).1 (v 0).2 = 8 * K ^ 2 := by
    simpa only [v, add_zero] using hRT
  exact ⟨T, hT, hRT, hpass, hDT, hg, huniq,
    proposition22_section_asymptotics ha hK hv hvfree hAv hVv hUv hCv hRv,
    proposition22_section_neighborhood ha hK hv hvfree hAv hVv hUv hCv hRv⟩

end EulerLean.Vortex
