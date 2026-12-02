import EulerLean.Euler.CompactStreamCanonicalRecovery
import EulerLean.Euler.StreamTestDerivatives
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Genuine vorticity paths of a compact spacetime stream

The vorticity is literally Delta_x P(t,x)/(2*pi). Its actual joint second
Frechet derivative gives joint smoothness and compact support. The fixed
spatial recovery theorem identifies its canonical velocity at every time.
Actual compactness supplies a common spatial carrier; a true global
Lipschitz constant and the carrier's indicator Lp norms yield strong path
continuity and uniform finite norm bounds. None is a supplied path oracle.
No Euler or flow-existence claim is made by these scalar-stream results.
-/

noncomputable section
namespace EulerLean.Euler.CompactStreamVorticityPath

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

abbrev SpaceTime := ℝ × Plane

def vorticity (P : SpaceTime → ℝ) (t : ℝ) : Plane → ℝ :=
  CompactStreamCanonicalRecovery.vorticity (fun x => P (t, x))

theorem smooth_slice {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane => P (t, x)) :=
  hP.comp (contDiff_const.prodMk contDiff_id)

theorem compact_slice {P : SpaceTime → ℝ} (hc : HasCompactSupport P) (t : ℝ) :
    HasCompactSupport (fun x : Plane => P (t, x)) := by
  have he : Topology.IsClosedEmbedding (Prod.mk t : Plane → SpaceTime) := by
    refine ⟨isEmbedding_prodMkRight t, ?_⟩
    have hr : Set.range (Prod.mk t : Plane → SpaceTime) = ({t} : Set ℝ) ×ˢ univ := by
      ext p
      simp only [mem_range, mem_prod, mem_singleton_iff, mem_univ, and_true]
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩
    rw [hr]
    exact isClosed_singleton.prod isClosed_univ
  exact hc.comp_isClosedEmbedding he

theorem memLp_at {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (t : ℝ) (p : ℝ≥0∞) : MemLp (vorticity P t) p volume :=
  CompactStreamCanonicalRecovery.memLp_vorticity (smooth_slice hP t) (compact_slice hc t) p

theorem canonicalVelocity_at {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (t : ℝ) (x : Plane) :
    Integrable (fun y : Plane => vorticity P t y • kernel (x - y)) volume ∧
      canonicalVelocity (vorticity P t) x = perp (gradient (fun y : Plane => P (t, y)) x) :=
  CompactStreamCanonicalRecovery.canonicalVelocity_vorticity (smooth_slice hP t) (compact_slice hc t) x

theorem canonicalVelocity_eq_streamTest {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) (t : ℝ) :
    canonicalVelocity (vorticity P t) = fun x => StreamTestDerivatives.streamTest P (t, x) :=
  funext fun x => (canonicalVelocity_at hP hc t x).2

/-- The actual spatial second derivative is the actual joint Hessian
evaluated on spatial injections; no mixed jet is supplied. -/
theorem spatial_second {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (t : ℝ) (x v : Plane) :
    fderiv ℝ (fderiv ℝ (fun y : Plane => P (t, y))) x v v =
      fderiv ℝ (fderiv ℝ P) (t, x) (0, v) (0, v) := by
  have hD := (contDiff_infty_iff_fderiv.mp hP).2
  have hd := StreamTestDerivatives.spatialPart.hasFDerivAt.comp (t, x)
    ((hD.differentiable (by simp)) (t, x)).hasFDerivAt
  have hi : HasFDerivAt (fun y : Plane => (t, y))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hc := hd.comp x hi
  have he : (fun y : Plane => StreamTestDerivatives.spatialPart (fderiv ℝ P (t, y))) =
      fderiv ℝ (fun y : Plane => P (t, y)) := by
    funext y
    exact (StreamTestDerivatives.fderiv_spatial_slice ((hP.differentiable (by simp)) (t, y))).symm
  change HasFDerivAt (fun y : Plane => StreamTestDerivatives.spatialPart (fderiv ℝ P (t, y)))
    ((StreamTestDerivatives.spatialPart.comp (fderiv ℝ (fderiv ℝ P) (t, x))).comp
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))) x at hc
  rw [he] at hc
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, StreamTestDerivatives.spatialPart_apply]
      using congrArg (fun B : Plane →L[ℝ] Plane →L[ℝ] ℝ => B v v) hc.fderiv

theorem joint_formula {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (p : SpaceTime) :
    vorticity P p.1 p.2 =
      (fderiv ℝ (fderiv ℝ P) p (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ P) p (0, Complex.I) (0, Complex.I)) / (2 * Real.pi) := by
  unfold vorticity CompactStreamCanonicalRecovery.vorticity
  rw [CompactStreamCanonicalRecovery.laplacian_coordinates, spatial_second hP, spatial_second hP]

theorem contDiff_joint {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (vorticity P)) := by
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hP).2).2
  have hv (v : SpaceTime) : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (fderiv ℝ P) p v v) :=
    (hd.clm_apply contDiff_const).clm_apply contDiff_const
  rw [show Function.uncurry (vorticity P) = fun p =>
    (fderiv ℝ (fderiv ℝ P) p (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ P) p (0, Complex.I) (0, Complex.I)) / (2 * Real.pi) from funext (joint_formula hP)]
  exact ((hv (0, 1)).add (hv (0, Complex.I))).div_const _

theorem hasCompactSupport_joint {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) : HasCompactSupport (Function.uncurry (vorticity P)) := by
  have hh := ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
    (g := fun B : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ =>
      (B (0, 1) (0, 1) + B (0, Complex.I) (0, Complex.I)) / (2 * Real.pi)) (by simp)
  convert! hh using 1
  funext p
  exact joint_formula hP p

/-- ONE actual spatial compact carrier works before ALL physical times. -/
theorem exists_common_compact {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ t x, x ∉ K → vorticity P t x = 0 := by
  let K := Prod.snd '' tsupport (Function.uncurry (vorticity P))
  refine ⟨K, (hasCompactSupport_joint hP hc).image continuous_snd, ?_⟩
  intro t x hx
  by_contra hn
  exact hx ⟨(t, x), subset_tsupport _ hn, rfl⟩

/-- Actual global spacetime smoothness/compactness supplies a true time
Lipschitz bound; the constant is a conclusion after the stream data. -/
theorem exists_time_lipschitz {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) : ∃ L : ℝ≥0, ∀ s t x,
      ‖vorticity P s x - vorticity P t x‖ ≤ (L : ℝ) * dist s t := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_joint hP hc) (contDiff_joint hP) (by simp)
  refine ⟨L, fun s t x => ?_⟩
  have hh := hL.dist_le_mul (s, x) (t, x)
  change dist (vorticity P s x) (vorticity P t x) ≤ (L : ℝ) * dist (s, x) (t, x) at hh
  simp only [Prod.dist_eq, dist_self] at hh
  rw [max_eq_left (dist_nonneg : 0 ≤ dist s t)] at hh
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hh

/-- Genuine strong paths at EVERY exponent at least one (even infinity,
for this smooth compact family) follow from the proved common carrier and
time-Lipschitz estimate, using actual indicator Lp membership first. -/
theorem continuous_toLp {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t : ℝ => (memLp_at hP hc t p).toLp (vorticity P t)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨K, hK, hzero⟩ := exists_common_compact hP hc
  obtain ⟨L, hL⟩ := exists_time_lipschitz hP hc
  let I : Plane → ℝ := K.indicator (fun _ => 1)
  have hI : MemLp I p volume := memLp_indicator_const p hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  let m (t : ℝ) := memLp_at hP hc t p
  have hpoint (s t : ℝ) (x : Plane) :
      ‖vorticity P s x - vorticity P t x‖ ≤ ((L : ℝ) * dist s t) * ‖I x‖ := by
    by_cases hx : x ∈ K
    · simpa only [I, Set.indicator_of_mem hx, norm_one, mul_one] using hL s t x
    · rw [hzero s x hx, hzero t x hx]
      simp only [I, Set.indicator_of_notMem hx, sub_self, norm_zero, mul_zero, le_refl]
  have hbound (s t : ℝ) : ‖(m s).toLp (vorticity P s) - (m t).toLp (vorticity P t)‖ ≤
      ((L : ℝ) * dist s t) * ‖hI.toLp I‖ := by
    rw [← MemLp.toLp_sub]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [((m s).sub (m t)).coeFn_toLp, hI.coeFn_toLp] with x hx hxI
    rw [hx, hxI]
    exact hpoint s t x
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : Continuous (fun s : ℝ => dist s t) := continuous_id.dist continuous_const
  have hlim := ((hd.tendsto t).const_mul (L : ℝ)).mul_const ‖hI.toLp I‖
  simp only [dist_self, mul_zero, zero_mul] at hlim
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => hbound s t) hlim

theorem continuous_toLp_on {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) {p : ℝ≥0∞} (hp : 1 ≤ p) (T : ℝ) :
    by
      let : Fact (1 ≤ p) := ⟨hp⟩
      exact Continuous (fun t : Icc (0 : ℝ) T => (memLp_at hP hc t p).toLp (vorticity P t)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  exact (continuous_toLp hP hc hp).comp continuous_subtype_val

/-- The actual smooth compact family has finite uniform L1/L-infinity
norm sum on ALL real times. These qualitative constants are chosen after
the actual stream; no bound is supplied or converted from an infinite norm. -/
theorem uniform_norm_bound {P : SpaceTime → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hc : HasCompactSupport P) : ∃ M ≥ 0, ∀ t : ℝ,
      (eLpNorm (vorticity P t) 1 volume).toReal + (eLpNorm (vorticity P t) ⊤ volume).toReal ≤ M := by
  obtain ⟨K, hK, hzero⟩ := exists_common_compact hP hc
  obtain ⟨B, hB⟩ := (hasCompactSupport_joint hP hc).exists_bound_of_continuous (contDiff_joint hP).continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0))
  let I : Plane → ℝ := K.indicator (fun _ => 1)
  have hI (p : ℝ≥0∞) : MemLp I p volume :=
    memLp_indicator_const p hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have hb (t : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
      (eLpNorm (vorticity P t) p volume).toReal ≤ B * (eLpNorm I p volume).toReal := by
    let : Fact (1 ≤ p) := ⟨hp⟩
    have hh : ‖(memLp_at hP hc t p).toLp (vorticity P t)‖ ≤ B * ‖(hI p).toLp I‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_at hP hc t p).coeFn_toLp, (hI p).coeFn_toLp] with x hx hxI
      rw [hx, hxI]
      by_cases hk : x ∈ K
      · have hbt : ‖vorticity P t x‖ ≤ B := hB (t, x)
        simpa only [I, Set.indicator_of_mem hk, norm_one, mul_one] using hbt
      · rw [hzero t x hk]
        simp only [I, Set.indicator_of_notMem hk, norm_zero, mul_zero, le_refl]
    simpa only [Lp.norm_toLp] using hh
  refine ⟨B * ((eLpNorm I 1 volume).toReal + (eLpNorm I ⊤ volume).toReal),
    mul_nonneg hB0 (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), fun t => ?_⟩
  exact (add_le_add (hb t 1 le_rfl) (hb t ⊤ le_top)).trans_eq (by ring)

end EulerLean.Euler.CompactStreamVorticityPath
