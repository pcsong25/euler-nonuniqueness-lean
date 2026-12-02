import EulerLean.Vortex.NeighborContinuation

/-!
# Initial outgoing margins from the actual central reference

Source: Proposition 2.2, PDF p.15, the preparation of (2.15) from the actual
reference section R=8K². The limiting direction is the one defined by the
reference orbit's convergent integral. It is never imposed as an alignment
assumption or adjusted for a neighboring state.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace EulerLean.Vortex.ReferenceMargins

open Intrinsic ConfigurationField GeneralPairs

def reference (u : ℝ → VortexState) : Configuration := centralState (u 0).1 (u 0).2

theorem determinant_eq_neg_inner_perp (m d : Plane) :
    Outgoing.determinant m d = -inner ℝ m (perp d) := by
  simp only [Outgoing.determinant, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, perp_re, perp_im]
  ring

theorem determinant_perp (m e : Plane) : Outgoing.determinant m (perp e) = inner ℝ m e := by
  simp only [Outgoing.determinant, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, perp_re, perp_im]
  ring

theorem determinant_sub_right (m d f : Plane) :
    Outgoing.determinant m (d - f) = Outgoing.determinant m d - Outgoing.determinant m f := by
  simp only [Outgoing.determinant, Complex.sub_re, Complex.sub_im]
  ring

theorem abs_determinant_le (m d : Plane) : |Outgoing.determinant m d| ≤ ‖m‖ * ‖d‖ := by
  rw [determinant_eq_neg_inner_perp, abs_neg]
  simpa only [NeighborBootstrap.norm_perp] using abs_real_inner_le_norm m (perp d)

/-- The source dot and determinant identities turn the proved reference
tail into longitudinal and transverse initial margins. -/
theorem aligned_margins {K : ℝ} {m d e : Plane} (hK : 1024 ≤ K)
    (htail : ‖d - perp e‖ ≤ 256 / K ^ 2) (hm : ‖m‖ ≤ 3 * K)
    (hdot : inner ℝ m d = 1 / 2)
    (hdet : Outgoing.determinant m d = Real.sqrt (16 * K ^ 2 - 1) / 2) :
    3 * K ≤ inner ℝ (m + m) e ∧ |inner ℝ (m + m) (perp e)| ≤ K / 16 := by
  have hKpos : 0 < K := by linarith
  have htail' : ‖perp e - d‖ ≤ 256 / K ^ 2 := by rw [norm_sub_rev]; exact htail
  have herror : ‖m‖ * ‖perp e - d‖ ≤ 768 / K := by
    calc
      _ ≤ (3 * K) * (256 / K ^ 2) :=
        mul_le_mul hm htail' (norm_nonneg _) (by linarith)
      _ = 768 / K := by field_simp; ring
  have hde := (abs_determinant_le m (perp e - d)).trans herror
  have hie := (abs_real_inner_le_norm m (perp e - d)).trans herror
  have hpar_eq : inner ℝ (m + m) e - Real.sqrt (16 * K ^ 2 - 1) =
      2 * Outgoing.determinant m (perp e - d) := by
    rw [determinant_sub_right, determinant_perp, hdet, inner_add_left]
    ring
  have htrans_eq : inner ℝ (m + m) (perp e) - 1 = 2 * inner ℝ m (perp e - d) := by
    rw [inner_sub_right, hdot, inner_add_left]
    ring
  have hparerr : |inner ℝ (m + m) e - Real.sqrt (16 * K ^ 2 - 1)| ≤ 1536 / K := by
    rw [hpar_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hde (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have htranserr : |inner ℝ (m + m) (perp e) - 1| ≤ 1536 / K := by
    rw [htrans_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hie (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hroot : 7 / 2 * K ≤ Real.sqrt (16 * K ^ 2 - 1) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have herrsmall : 1536 / K ≤ K / 2 := (div_le_iff₀ hKpos).mpr (by nlinarith)
  have htranssmall : 1536 / K ≤ K / 16 - 1 := (div_le_iff₀ hKpos).mpr (by nlinarith)
  have htriangle := abs_add_le (inner ℝ (m + m) (perp e) - 1) (1 : ℝ)
  rw [sub_add_cancel, abs_one] at htriangle
  constructor
  · have := (abs_le.mp hparerr).1
    linarith
  · linarith

theorem central_d₁ (z w : Plane) : d₁ (centralState z w) = Outgoing.pairVector z w := by
  simp only [d₁, centralState_zero, centralState_two, Outgoing.pairVector]

theorem central_d₂ (z w : Plane) : d₂ (centralState z w) = -Outgoing.pairVector z w := by
  simp only [d₂, centralState_one, centralState_three, Outgoing.pairVector]
  ring

theorem central_q (z w : Plane) :
    q (centralState z w) = Outgoing.pairMidpoint z w + Outgoing.pairMidpoint z w := by
  simp only [q, m₁, m₂, centralState_zero, centralState_one, centralState_two,
    centralState_three, Outgoing.pairMidpoint]
  ring

/-- The actual integral-defined reference direction satisfies all stronger
initial margins at R=8K². No reference alignment is an input. -/
theorem reference_margins {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 1024 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ‖OutgoingAsymptotics.outDirection u‖ = 1 ∧
      ‖d₁ (reference u) - perp (OutgoingAsymptotics.outDirection u)‖ ≤ 1 / 4096 ∧
      ‖d₂ (reference u) - -perp (OutgoingAsymptotics.outDirection u)‖ ≤ 1 / 4096 ∧
      3 * K ≤ inner ℝ (q (reference u)) (OutgoingAsymptotics.outDirection u) ∧
      |inner ℝ (q (reference u)) (perp (OutgoingAsymptotics.outDirection u))| ≤ K / 16 := by
  have hKpos : 0 < K := by linarith
  have hzero : (0 : ℝ) ∈ Ici 0 := by simp
  obtain ⟨_, _, _, heunit, hperp, htail⟩ := OutgoingAsymptotics.vector_asymptotics ha
    (by linarith : 16 ≤ K) hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  have htail₀ : ‖OutgoingAsymptotics.vector u 0 - perp (OutgoingAsymptotics.outDirection u)‖ ≤
      256 / K ^ 2 := by simpa only [add_zero, hperp] using htail 0 hzero
  have hsmall : 256 / K ^ 2 ≤ 1 / 4096 :=
    (div_le_iff₀ (sq_pos_of_pos hKpos)).mpr (by nlinarith)
  have htime := OutgoingAsymptotics.time_estimates ha (by linarith : 16 ≤ K)
    hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  have hm : ‖OutgoingAsymptotics.midpoint u 0‖ ≤ 3 * K := by
    simpa only [add_zero] using (htime 0 hzero).2.2.2.1
  have hf := hfree 0 ha
  have hgeom := Outgoing.pair_geometry hf.1 hf.2.1 hA₀ hV₀ hC₀
  have hdot : inner ℝ (OutgoingAsymptotics.midpoint u 0) (OutgoingAsymptotics.vector u 0) = 1 / 2 :=
    hgeom.2.2.1
  have hdet : Outgoing.determinant (OutgoingAsymptotics.midpoint u 0) (OutgoingAsymptotics.vector u 0) =
      Real.sqrt (16 * K ^ 2 - 1) / 2 := by
    have hd := hgeom.2.2.2
    rw [hR₀, show 2 * (8 * K ^ 2) - 1 = 16 * K ^ 2 - 1 by ring] at hd
    exact hd
  have halign := aligned_margins hK htail₀ hm hdot hdet
  have hd₁ : ‖d₁ (reference u) - perp (OutgoingAsymptotics.outDirection u)‖ ≤ 1 / 4096 := by
    simpa only [reference, central_d₁, OutgoingAsymptotics.vector] using htail₀.trans hsmall
  have hd₂ : ‖d₂ (reference u) - -perp (OutgoingAsymptotics.outDirection u)‖ ≤ 1 / 4096 := by
    rw [reference, central_d₂, neg_sub_neg, norm_sub_rev]
    exact htail₀.trans hsmall
  refine ⟨heunit, hd₁, hd₂, ?_, ?_⟩
  · simpa only [reference, central_q, OutgoingAsymptotics.midpoint] using halign.1
  · simpa only [reference, central_q, OutgoingAsymptotics.midpoint] using halign.2

/-- Coordinate closeness perturbs each pair vector and the midpoint
difference by at most twice the coordinate tolerance. -/
theorem pair_difference_bounds {x y : Configuration} {ζ : ℝ}
    (hnear : ∀ i : Fin 4, ‖x i - y i‖ ≤ ζ) :
    ‖d₁ x - d₁ y‖ ≤ 2 * ζ ∧ ‖d₂ x - d₂ y‖ ≤ 2 * ζ ∧ ‖q x - q y‖ ≤ 2 * ζ := by
  have hd₁eq : d₁ x - d₁ y = (x 0 - y 0) - (x 2 - y 2) := by unfold d₁; ring
  have hd₂eq : d₂ x - d₂ y = (x 1 - y 1) - (x 3 - y 3) := by unfold d₂; ring
  have hm₁eq : m₁ x - m₁ y = ((x 0 - y 0) + (x 2 - y 2)) / 2 := by unfold m₁; ring
  have hm₂eq : m₂ x - m₂ y = ((x 1 - y 1) + (x 3 - y 3)) / 2 := by unfold m₂; ring
  have hm₁ : ‖m₁ x - m₁ y‖ ≤ ζ := by
    rw [hm₁eq, norm_div]
    norm_num
    linarith [norm_add_le (x 0 - y 0) (x 2 - y 2), hnear 0, hnear 2]
  have hm₂ : ‖m₂ x - m₂ y‖ ≤ ζ := by
    rw [hm₂eq, norm_div]
    norm_num
    linarith [norm_add_le (x 1 - y 1) (x 3 - y 3), hnear 1, hnear 3]
  have hqeq : q x - q y = (m₁ x - m₁ y) - (m₂ x - m₂ y) := by unfold q; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd₁eq]
    linarith [norm_sub_le (x 0 - y 0) (x 2 - y 2), hnear 0, hnear 2]
  · rw [hd₂eq]
    linarith [norm_sub_le (x 1 - y 1) (x 3 - y 3), hnear 1, hnear 3]
  · rw [hqeq]
    linarith [norm_sub_le (m₁ x - m₁ y) (m₂ x - m₂ y)]

/-- The explicit source neighborhood transfers the proved reference margins
to every nearby full configuration. Centering is unnecessary for this bound. -/
theorem nearby_initial_margins {x y : Configuration} {K : ℝ} {e : Plane}
    (hK : 1024 ≤ K) (he : ‖e‖ = 1)
    (h₁ : ‖d₁ y - perp e‖ ≤ 1 / 4096) (h₂ : ‖d₂ y - -perp e‖ ≤ 1 / 4096)
    (hparallel : 3 * K ≤ inner ℝ (q y) e)
    (htransverse : |inner ℝ (q y) (perp e)| ≤ K / 16)
    (hnear : ∀ i : Fin 4, ‖x i - y i‖ < 1 / 4096) :
    ‖d₁ x - perp e‖ ≤ 1 / 256 ∧ ‖d₂ x - -perp e‖ ≤ 1 / 256 ∧
      2 * K ≤ inner ℝ (q x) e ∧ |inner ℝ (q x) (perp e)| ≤ K / 8 := by
  obtain ⟨hd₁, hd₂, hq⟩ := pair_difference_bounds (fun i => (hnear i).le)
  have htri₁ : ‖d₁ x - perp e‖ ≤ ‖d₁ x - d₁ y‖ + ‖d₁ y - perp e‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (d₁ x - d₁ y) (d₁ y - perp e)
  have htri₂ : ‖d₂ x - -perp e‖ ≤ ‖d₂ x - d₂ y‖ + ‖d₂ y - -perp e‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (d₂ x - d₂ y) (d₂ y - -perp e)
  have hparerr := abs_real_inner_le_norm (q x - q y) e
  rw [inner_sub_left, he, mul_one] at hparerr
  have htranserr := abs_real_inner_le_norm (q x - q y) (perp e)
  rw [inner_sub_left, NeighborBootstrap.norm_perp, he, mul_one] at htranserr
  have hparlower := (abs_le.mp (hparerr.trans hq)).1
  have htriangle := abs_add_le (inner ℝ (q x) (perp e) - inner ℝ (q y) (perp e))
    (inner ℝ (q y) (perp e))
  rw [sub_add_cancel] at htriangle
  exact ⟨by linarith, by linarith, by linarith, by linarith [htranserr.trans hq]⟩

/-- Every state in the explicit reference neighborhood has a genuine global
full four-vortex evolution. Only the reference follows the central orbit;
nearby configurations retain their full degrees of freedom. -/
theorem nearby_global {u : ℝ → VortexState} {a K : ℝ} (ha : a < 0) (hK : 1024 ≤ K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t ∈ Ioi a, u t ∈ EulerLean.Vortex.collisionFree)
    (hA₀ : A (u 0).1 (u 0).2 = 1) (hV₀ : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU₀ : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC₀ : 0 < C (u 0).1 (u 0).2)
    (hR₀ : R (u 0).1 (u 0).2 = 8 * K ^ 2) :
    ∀ x : Configuration, (∀ i : Fin 4, ‖x i - reference u i‖ < 1 / 4096) →
      ∃ ε > 0, ∃ y : ℝ → Configuration, y 0 = x ∧
        (∀ t ∈ Ioi (-ε), y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t) ∧
        ∀ t ∈ Ici 0, NeighborBootstrap.Provisional K (OutgoingAsymptotics.outDirection u) t (y t) ∧
          ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y t i - y t j‖ := by
  obtain ⟨he, h₁, h₂, hpar, htrans⟩ := reference_margins ha hK hu hfree hA₀ hV₀ hU₀ hC₀ hR₀
  intro x hnear
  obtain ⟨hx₁, hx₂, hxpar, hxtrans⟩ := nearby_initial_margins hK he h₁ h₂ hpar htrans hnear
  exact NeighborContinuation.exists_global_forward (by linarith : 128 ≤ K) he hx₁ hx₂ hxpar hxtrans

/-- The initial neighborhood and global nearby evolutions for the actual
source orbit, with one fixed θ and the same orbit shifted at its true crossing
of R=8K². This does not yet assert the nearby limiting velocities or exit map. -/
theorem exists_source_neighborhood (h θ K : ℝ) (hh : 0 < h) (hhsmall : h < 1 / 16)
    (hK : 1024 ≤ K) :
    ∃ u : ℝ → VortexState, u 0 = Outgoing.initialState h θ ∧
      (∀ t ∈ Ici 0, u t ∈ EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      ∃ T > 0, R (u T).1 (u T).2 = 8 * K ^ 2 ∧
      (let v : ℝ → VortexState := fun s => u (T + s)
       ‖OutgoingAsymptotics.outDirection v‖ = 1 ∧
       ∀ x : Configuration, (∀ i : Fin 4, ‖x i - reference v i‖ < 1 / 4096) →
         ∃ ε > 0, ∃ y : ℝ → Configuration, y 0 = x ∧
           (∀ t ∈ Ioi (-ε), y t ∈ ConfigurationField.collisionFree ∧ HasDerivAt y (field (y t)) t) ∧
           ∀ t ∈ Ici 0, NeighborBootstrap.Provisional K (OutgoingAsymptotics.outDirection v) t (y t) ∧
             ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖y t i - y t j‖) := by
  obtain ⟨ε, hε, u, hu₀, hu, _, _, _, _, hsections⟩ :=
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
  have hvfree (s : ℝ) (hs : s ∈ Ioi a) : v s ∈ EulerLean.Vortex.collisionFree :=
    (hu (T + s) (hshift s hs)).1
  have hTT : T ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans hT
  obtain ⟨_, _, hAt, hVt, hUt, _, hCt, _⟩ := hu T hTT
  have hAv : A (v 0).1 (v 0).2 = 1 := by simpa only [v, add_zero] using hAt
  have hVv : ActualSaddle.V (v 0).1 (v 0).2 = 0 := by simpa only [v, add_zero] using hVt
  have hUv : 0 < ActualSaddle.U (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hUt
  have hCv : 0 < C (v 0).1 (v 0).2 := by simpa only [v, add_zero] using hCt
  have hRv : R (v 0).1 (v 0).2 = 8 * K ^ 2 := by simpa only [v, add_zero] using hRT
  have hmargins := reference_margins ha hK hv hvfree hAv hVv hUv hCv hRv
  refine ⟨u, hu₀, ?_, T, hT, hRT, hmargins.1, ?_⟩
  · intro t ht
    have htu : t ∈ Ioi (-ε) := (neg_neg_of_pos hε).trans_le ht
    exact ⟨(hu t htu).1, (hu t htu).2.1⟩
  · exact nearby_global ha hK hv hvfree hAv hVv hUv hCv hRv

end EulerLean.Vortex.ReferenceMargins
