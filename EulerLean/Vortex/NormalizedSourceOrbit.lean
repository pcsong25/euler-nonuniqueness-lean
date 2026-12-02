import EulerLean.Vortex.RotationNormalization

/-!
# Constructing the fixed normalized source orbit

Source: Proposition 2.4, PDF pp.17–19, using the actual outgoing orbit
and section crossing of Proposition 2.2. The original orbit is constructed
first, shifted at its true crossing of R=8K², and then rotated once by the
actual integral-defined limiting direction. No source length, circulation,
phase, or later observation time enters these choices.
-/

noncomputable section

namespace EulerLean.Vortex.NormalizedSourceOrbit

open Set MeasureTheory Intrinsic RotationNormalization

/-- Preserve the full provenance of the normalized orbit: original source
data, one actual crossing, one time shift on that same orbit, and one fixed
physical rotation. Both the orbit and its crossing are conclusions. -/
theorem exists_normalized_source (h θ K : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16)
    (hK : 16 ≤ K) :
    ∃ ζ : ℝ → VortexState, ζ 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, ζ t ∈ collisionFree ∧ HasDerivAt ζ (isolatedField (ζ t)) t) ∧
      ∃ T > 0, R (ζ T).1 (ζ T).2 = 8 * K ^ 2 ∧
        ∃ q : Circle, ∃ a < 0,
          let u := rotateOrbit q (fun s => ζ (T + s))
          OutgoingAsymptotics.outDirection u = 1 ∧
          (∀ t ∈ Ioi a, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
          IntegrableOn (OutgoingAsymptotics.vectorVelocity u) (Ioi 0) ∧
          A (u 0).1 (u 0).2 = 1 ∧ ActualSaddle.V (u 0).1 (u 0).2 = 0 ∧
          0 < ActualSaddle.U (u 0).1 (u 0).2 ∧ 0 < C (u 0).1 (u 0).2 ∧
          R (u 0).1 (u 0).2 = 8 * K ^ 2 := by
  obtain ⟨ε, hε, ζ, hζ₀, hζ, _, _, _, _, hsections⟩ :=
    GlobalOutgoing.exists_source_orbit h θ hh hhsmall
  have hsnonneg := Real.sqrt_nonneg (h ^ 2 + 16)
  have hsq := Real.sq_sqrt (show 0 ≤ h ^ 2 + 16 by positivity)
  have hsbound : Real.sqrt (h ^ 2 + 16) < 5 := by nlinarith
  have hsum : h + Real.sqrt (h ^ 2 + 16) < 8 := by linarith
  have hsum2 : (h + Real.sqrt (h ^ 2 + 16)) ^ 2 < 64 := by
    nlinarith only [(sq_lt_sq₀ (show 0 ≤ h + Real.sqrt (h ^ 2 + 16) by positivity)
      (show (0 : ℝ) ≤ 8 by norm_num)).mpr hsum]
  have hRh : Outgoing.initialRadius h < 4 := by unfold Outgoing.initialRadius; nlinarith
  have hrout : Outgoing.initialRadius h < 8 * K ^ 2 := by nlinarith
  obtain ⟨T, hT, hRT, _, _, _⟩ := hsections (8 * K ^ 2) hrout
  let a : ℝ := -ε - T
  let v : ℝ → VortexState := fun s => ζ (T + s)
  have ha : a < 0 := by dsimp only [a]; linarith
  have hshift (s : ℝ) (hs : s ∈ Ioi a) : T + s ∈ Ioi (-ε) := by
    change a < s at hs
    dsimp only [a] at hs
    change -ε < T + s
    linarith
  have hv (s : ℝ) (hs : s ∈ Ioi a) : HasDerivAt v (isolatedField (v s)) s := by
    have hd := (hζ (T + s) (hshift s hs)).2.1.scomp s ((hasDerivAt_id s).const_add T)
    simpa only [v, Function.comp_def, id_eq, one_smul] using hd
  have hvfree (s : ℝ) (hs : s ∈ Ioi a) : v s ∈ collisionFree :=
    (hζ (T + s) (hshift s hs)).1
  have hTT : T ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans hT
  obtain ⟨_, _, hAt, hVt, hUt, _, hCt, _⟩ := hζ T hTT
  have hAv : A (v 0).1 (v 0).2 = 1 := by simpa only [v, add_zero] using hAt
  have hVv : ActualSaddle.V (v 0).1 (v 0).2 = 0 := by simpa only [v, add_zero] using hVt
  have hUv : 0 < ActualSaddle.U (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hUt
  have hCv : 0 < C (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hCt
  have hRv : R (v 0).1 (v 0).2 = 8 * K ^ 2 := by simpa only [v, add_zero] using hRT
  obtain ⟨q, hq⟩ := actual_normalized_outgoing ha hK hv hvfree hAv hVv hUv hCv hRv
  refine ⟨ζ, hζ₀, ?_, T, hT, hRT, q, a, ha, hq⟩
  intro t ht
  have htu : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
  exact ⟨(hζ t htu).1, (hζ t htu).2.1⟩

/-- For every outgoing section K≥16, construct one normalized actual source
orbit before quantifying over any length, circulation, phase, or time scale.
The original source datum used here has h=1/32 and θ=0. -/
theorem exists_normalized_outgoing (K : ℝ) (hK : 16 ≤ K) :
    ∃ a < 0, ∃ u : ℝ → VortexState,
      (∀ t ∈ Ioi a, u t ∈ collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      A (u 0).1 (u 0).2 = 1 ∧ ActualSaddle.V (u 0).1 (u 0).2 = 0 ∧
      0 < ActualSaddle.U (u 0).1 (u 0).2 ∧ 0 < C (u 0).1 (u 0).2 ∧
      R (u 0).1 (u 0).2 = 8 * K ^ 2 ∧
      IntegrableOn (OutgoingAsymptotics.vectorVelocity u) (Ioi 0) ∧
      OutgoingAsymptotics.outDirection u = 1 := by
  obtain ⟨ζ, _, _, T, _, _, q, a, ha, hdir, hu, hint, hA, hV, hU, hC, hR⟩ :=
    exists_normalized_source (1 / 32) 0 K (by norm_num) (by norm_num) hK
  exact ⟨a, ha, rotateOrbit q (fun s => ζ (T + s)), hu, hA, hV, hU, hC, hR, hint, hdir⟩

end EulerLean.Vortex.NormalizedSourceOrbit
