/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import EulerLean.Foundation.PlaneMeasure

/-!
# Genuine finite smooth-core Calderon-Zygmund stopping cubes

The finite prepartition assembly pattern is adapted from the read-only
LeanPDE revision 188c7213dc6d05ac2eb37bfaa612fac638d51d4e, original path
PDE/Analysis/BoxIntegral/Partition/Stopping.lean, SHA256
0c81d9bf18500f159b0854924249ac9dabe9aaae8e29f25742b35d8a3e43c528.
Its Apache copyright header is retained; the license is reproduced in
LICENSES/LeanPDE-Apache-2.0.txt. No private module is imported or modified.
The generalized private contraction theorem is NOT ported: primary mathlib
central-bisection subbox induction supplies finiteness here.

An actual continuous compact scalar source and height a>0 give an actual
finite disjoint family of axis-aligned squares. Each selected square has
average absolute value strictly above a and at most 4a; their union covers
{|f|>4a}, and outside it |f|<=4a pointwise. Their total volume is at most
||f||_1/a, with genuine global and box integrability proved first. The root
square containing the source and its small average are DERIVED.

The finite construction stops a parent with average at most 4a whenever a
child exceeds 4a; the actual quarter-volume identity forces the parent's
average above a. Otherwise it recurses. Continuity supplies actual local
termination: above a there is a neighborhood with uniform lower density;
at or below a there is a neighborhood disjoint from {|f|>4a}. Primary
compact subbox induction then produces a FINITE prepartition. No finiteness
of the maximal cover of {|f|>a}, stopping property or differentiation oracle
is assumed. These finite families are in particular countable.

Boxes use real coordinates with half-open convention (lower,upper], so
selected cubes are genuinely disjoint including their boundaries. The final
plane theorem pulls them back through the actual orthonormal real/imaginary
coordinates; the primary volume-preserving equivalence transfers both their
volumes and tested masses to the physical Euclidean plane without a factor.

This is the stopping-cover leaf. Good/bad function construction, bad mean
zero and L1 sums, singular-integral weak type and general-q interpolation
remain separate obligations; none is supplied as a structure field here.
-/

noncomputable section
namespace EulerLean.Euler.CalderonZygmundStopping
open Set Filter MeasureTheory BoxIntegral BoxIntegral.Prepartition
open scoped Topology
abbrev Coordinates := Fin 2 → ℝ
abbrev Cube := Box (Fin 2)

def IsCube (I : Cube) : Prop := I.upper 0 - I.lower 0 = I.upper 1 - I.lower 1
def volumeReal (I : Cube) : ℝ := (volume : Measure Coordinates).real I
def mass (f : Coordinates → ℝ) (I : Cube) : ℝ := ∫ x in I, ‖f x‖

theorem volumeReal_pos (I : Cube) : 0 < volumeReal I := by
  rw [volumeReal, measureReal_def, Box.volume_apply', Fin.prod_univ_two]
  exact mul_pos (sub_pos.mpr (I.lower_lt_upper 0)) (sub_pos.mpr (I.lower_lt_upper 1))

theorem child_volume {I J : Cube} (hJ : J ∈ splitCenter I) : volumeReal J = volumeReal I / 4 := by
  rw [volumeReal, volumeReal, measureReal_def, measureReal_def,
    Box.volume_apply', Box.volume_apply', Fin.prod_univ_two, Fin.prod_univ_two,
    upper_sub_lower_of_mem_splitCenter hJ 0, upper_sub_lower_of_mem_splitCenter hJ 1]
  ring

theorem child_isCube {I J : Cube} (hI : IsCube I) (hJ : J ∈ splitCenter I) : IsCube J := by
  dsimp only [IsCube] at hI ⊢
  rw [upper_sub_lower_of_mem_splitCenter hJ 0, upper_sub_lower_of_mem_splitCenter hJ 1, hI]

theorem integrableOn_mass {f : Coordinates → ℝ} (hf : Continuous f) (I : Cube) :
    IntegrableOn (fun x => ‖f x‖) I volume :=
  (hf.norm.continuousOn.integrableOn_compact' I.isCompact_Icc I.measurableSet_Icc).mono_set
    Box.coe_subset_Icc

theorem mass_mono {f : Coordinates → ℝ} (hf : Continuous f) {I J : Cube} (hIJ : I ≤ J) :
    mass f I ≤ mass f J := by
  apply setIntegral_mono_set (integrableOn_mass hf J)
    (Eventually.of_forall fun x => norm_nonneg _)
  exact Eventually.of_forall fun x hx => hIJ hx

theorem exists_finite_stopping_cover {f : Coordinates → ℝ} (hf : Continuous f)
    {a : ℝ} (ha : 0 < a) (I : Cube) (hI : IsCube I)
    (hmean : mass f I ≤ 4 * a * volumeReal I) :
    ∃ π : Prepartition I,
      {x : Coordinates | 4 * a < ‖f x‖} ∩ (I : Set Coordinates) ⊆ π.iUnion ∧
      ∀ J ∈ π, IsCube J ∧ a * volumeReal J < mass f J ∧ mass f J ≤ 4 * a * volumeReal J := by
  classical
  let E : Set Coordinates := {x | 4 * a < ‖f x‖}
  let small : Cube → Prop := fun J => mass f J ≤ 4 * a * volumeReal J
  apply I.subbox_induction_on (p := fun J => IsCube J → small J →
    ∃ π : Prepartition J, E ∩ (J : Set Coordinates) ⊆ π.iUnion ∧
      ∀ Q ∈ π, IsCube Q ∧ a * volumeReal Q < mass f Q ∧ small Q) ?_ ?_ hI hmean
  · intro J hJI hchildren hJcube hJsmall
    by_cases hbad : ∃ K ∈ splitCenter J, ¬small K
    · obtain ⟨K, hK, hKbad⟩ := hbad
      have hlow : a * volumeReal J < mass f J := by
        have hv := child_volume hK
        have hm := mass_mono hf ((splitCenter J).le_of_mem hK)
        dsimp only [small] at hKbad
        have hstrict := lt_of_not_ge hKbad
        nlinarith
      refine ⟨single J J le_rfl, ?_, ?_⟩
      · rw [iUnion_single]
        exact inter_subset_right
      · intro Q hQ
        have hQJ := (mem_single le_rfl).mp hQ
        subst Q
        exact ⟨hJcube, hlow, hJsmall⟩
    · have hex (K : Cube) : ∃ π : Prepartition K, K ∈ splitCenter J →
          E ∩ (K : Set Coordinates) ⊆ π.iUnion ∧
            ∀ Q ∈ π, IsCube Q ∧ a * volumeReal Q < mass f Q ∧ small Q := by
        by_cases hK : K ∈ splitCenter J
        · obtain ⟨π, hp⟩ := hchildren K hK (child_isCube hJcube hK)
            (by by_contra hh; exact hbad ⟨K, hK, hh⟩)
          exact ⟨π, fun _ => hp⟩
        · exact ⟨⊥, fun h => False.elim (hK h)⟩
      choose π hπ using hex
      refine ⟨(splitCenter J).biUnion π, ?_, ?_⟩
      · intro x hx
        have hxJ : x ∈ (splitCenter J).iUnion := by
          rw [(isPartition_splitCenter J).iUnion_eq]
          exact hx.2
        obtain ⟨K, hK, hxK⟩ := (splitCenter J).mem_iUnion.mp hxJ
        rw [iUnion_biUnion]
        exact mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hK, (hπ K hK).1 ⟨hx.1, hxK⟩⟩⟩
      · intro Q hQ
        obtain ⟨K, hK, hQK⟩ := (splitCenter J).mem_biUnion.mp hQ
        exact (hπ K hK).2 Q hQK
  · intro z hz
    by_cases hza : a < ‖f z‖
    · let c : ℝ := (a + ‖f z‖) / 2
      have hac : a < c := by dsimp only [c]; linarith
      have hcz : c < ‖f z‖ := by dsimp only [c]; linarith
      let U : Set Coordinates := {y | c < ‖f y‖}
      have hU : U ∈ 𝓝[I.Icc] z :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hf.norm).mem_nhds hcz)
      refine ⟨U, hU, ?_⟩
      intro J hJI m hzJ hJU hlength hJcube hJsmall
      have hm : c * volumeReal J ≤ mass f J := by
        have hcint : IntegrableOn (fun _ : Coordinates => c) J volume :=
          integrableOn_const (J.measure_coe_lt_top volume).ne
        have hm := setIntegral_mono_on hcint (integrableOn_mass hf J) J.measurableSet_coe
          (fun y hy => (hJU (Box.coe_subset_Icc hy)).le)
        simpa only [mass, setIntegral_const, smul_eq_mul, volumeReal, mul_comm] using hm
      refine ⟨single J J le_rfl, ?_, ?_⟩
      · rw [iUnion_single]
        exact inter_subset_right
      · intro Q hQ
        have hQJ := (mem_single le_rfl).mp hQ
        subst Q
        exact ⟨hJcube, (mul_lt_mul_of_pos_right hac (volumeReal_pos J)).trans_le hm, hJsmall⟩
    · have hzsmall : ‖f z‖ < 4 * a := by linarith [le_of_not_gt hza]
      let U : Set Coordinates := {y | ‖f y‖ < 4 * a}
      have hU : U ∈ 𝓝[I.Icc] z :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt hf.norm continuous_const).mem_nhds hzsmall)
      refine ⟨U, hU, ?_⟩
      intro J hJI m hzJ hJU hlength hJcube hJsmall
      refine ⟨⊥, ?_, by simp⟩
      intro x hx
      have hlo : 4 * a < ‖f x‖ := hx.1
      have hhi : ‖f x‖ < 4 * a := hJU (Box.coe_subset_Icc hx.2)
      exact False.elim (not_lt_of_ge hhi.le hlo)

theorem sum_mass_le {f : Coordinates → ℝ} (hf : Integrable f volume) {I : Cube}
    (π : Prepartition I) : (∑ J ∈ π.boxes, mass f J) ≤ ∫ x, ‖f x‖ := by
  calc
    _ = ∫ x in π.iUnion, ‖f x‖ := by
      rw [Prepartition.iUnion_def']
      exact (integral_biUnion_finset π.boxes (fun J _ => J.measurableSet_coe)
        π.pairwiseDisjoint (fun J _ => hf.norm.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hf.norm (Eventually.of_forall fun x => norm_nonneg _)

theorem sum_volume_le {f : Coordinates → ℝ} (hf : Integrable f volume) {a : ℝ} (ha : 0 < a)
    {I : Cube} (π : Prepartition I) (hbad : ∀ J ∈ π, a * volumeReal J < mass f J) :
    (∑ J ∈ π.boxes, volumeReal J) ≤ (∫ x, ‖f x‖) / a := by
  apply (le_div_iff₀ ha).mpr
  have hs : a * (∑ J ∈ π.boxes, volumeReal J) ≤ ∑ J ∈ π.boxes, mass f J := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ => (hbad J hJ).le
  linarith [sum_mass_le hf π]

def centeredCube (R : ℝ) (hR : 0 < R) : Cube :=
  ⟨fun _ => -R, fun _ => R, fun _ => by linarith⟩

theorem volumeReal_centeredCube {R : ℝ} (hR : 0 < R) :
    volumeReal (centeredCube R hR) = 4 * R ^ 2 := by
  rw [volumeReal, measureReal_def, Box.volume_apply', Fin.prod_univ_two]
  simp only [centeredCube]
  ring

theorem exists_root_cube {f : Coordinates → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) :
    ∃ I : Cube, IsCube I ∧ tsupport f ⊆ (I : Set Coordinates) ∧ mass f I ≤ a * volumeReal I := by
  obtain ⟨S, hS, hs⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  let M : ℝ := ∫ x : Coordinates, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let R : ℝ := 1 + S + M / a
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [div_nonneg hM ha.le]
  have hSR : S < R := by dsimp only [R]; linarith [div_nonneg hM ha.le]
  have hMR : M ≤ R * a := (div_le_iff₀ ha).mp (by dsimp only [R]; linarith [div_nonneg hM ha.le])
  refine ⟨centeredCube R hR, rfl, ?_, ?_⟩
  · intro x hx i
    have hb : |x i| ≤ S := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (hs x hx)
    change -R < x i ∧ x i ≤ R
    exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
  · have hm : mass f (centeredCube R hR) ≤ M :=
      setIntegral_le_integral (hf.integrable_of_hasCompactSupport hc).norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    rw [volumeReal_centeredCube]
    nlinarith

theorem exists_global_stopping_cover {f : Coordinates → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    ∃ (I : Cube) (π : Prepartition I), IsCube I ∧ tsupport f ⊆ (I : Set Coordinates) ∧
      {x : Coordinates | 4 * a < ‖f x‖} ⊆ π.iUnion ∧
      (∀ J ∈ π, IsCube J ∧ a * volumeReal J < mass f J ∧ mass f J ≤ 4 * a * volumeReal J) ∧
      (∑ J ∈ π.boxes, volumeReal J) ≤ (∫ x, ‖f x‖) / a ∧
      ∀ x ∉ π.iUnion, ‖f x‖ ≤ 4 * a := by
  obtain ⟨I, hI, hs, hm⟩ := exists_root_cube hf hc ha
  have hmean : mass f I ≤ 4 * a * volumeReal I := by
    have hv := volumeReal_pos I
    nlinarith
  obtain ⟨π, hcover, hbad⟩ := exists_finite_stopping_cover hf ha I hI hmean
  have he : {x : Coordinates | 4 * a < ‖f x‖} ⊆ π.iUnion := by
    intro x hx
    have hx' : 4 * a < ‖f x‖ := hx
    have hne : f x ≠ 0 := by intro hz; rw [hz, norm_zero] at hx'; linarith
    exact hcover ⟨hx, hs (subset_tsupport f hne)⟩
  refine ⟨I, π, hI, hs, he, hbad,
    sum_volume_le (hf.integrable_of_hasCompactSupport hc) ha π (fun J hJ => (hbad J hJ).2.1), ?_⟩
  intro x hx
  exact le_of_not_gt fun hh => hx (he hh)

def planeCube (I : Cube) : Set Plane := Complex.measurableEquivPi ⁻¹' (I : Set Coordinates)
def coordinateFunction (f : Plane → ℝ) (y : Coordinates) : ℝ := f (Complex.measurableEquivPi.symm y)

theorem planeCube_volume (I : Cube) : (volume : Measure Plane).real (planeCube I) = volumeReal I := by
  exact congrArg ENNReal.toReal (Complex.volume_preserving_equiv_pi.measure_preimage_emb
    Complex.measurableEquivPi.measurableEmbedding I)

theorem planeCube_mass (f : Plane → ℝ) (I : Cube) :
    (∫ x : Plane in planeCube I, ‖f x‖) = mass (coordinateFunction f) I := by
  have h := Complex.volume_preserving_equiv_pi.setIntegral_preimage_emb
    Complex.measurableEquivPi.measurableEmbedding (fun y => ‖coordinateFunction f y‖) (I : Set Coordinates)
  simpa only [planeCube, mass, coordinateFunction, MeasurableEquiv.symm_apply_apply] using h

theorem planeCubes_pairwiseDisjoint {I : Cube} (π : Prepartition I) :
    Set.Pairwise (π.boxes : Set Cube) (fun J K => Disjoint (planeCube J) (planeCube K)) := by
  intro J hJ K hK hne
  exact (π.disjoint_coe_of_mem hJ hK hne).preimage Complex.measurableEquivPi

theorem exists_plane_stopping_cover {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) :
    ∃ (I : Cube) (π : Prepartition I), Integrable f volume ∧
      (∀ J ∈ π, IntegrableOn f (planeCube J) volume) ∧ IsCube I ∧
      (∀ J ∈ π, IsCube J ∧
        a * (volume : Measure Plane).real (planeCube J) < ∫ x : Plane in planeCube J, ‖f x‖) ∧
      (∀ J ∈ π, (∫ x : Plane in planeCube J, ‖f x‖) ≤
        4 * a * (volume : Measure Plane).real (planeCube J)) ∧
      {x : Plane | 4 * a < ‖f x‖} ⊆ Complex.measurableEquivPi ⁻¹' π.iUnion ∧
      (∑ J ∈ π.boxes, (volume : Measure Plane).real (planeCube J)) ≤ (∫ x : Plane, ‖f x‖) / a ∧
      ∀ x ∉ Complex.measurableEquivPi ⁻¹' π.iUnion, ‖f x‖ ≤ 4 * a := by
  let e := Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph
  have hg : Continuous (coordinateFunction f) := hf.comp e.symm.continuous
  have hgc : HasCompactSupport (coordinateFunction f) := hc.comp_homeomorph e.symm
  obtain ⟨I, π, hI, hs, he, hbad, hv, hgood⟩ := exists_global_stopping_cover hg hgc ha
  have hM : (∫ y : Coordinates, ‖coordinateFunction f y‖) = ∫ x : Plane, ‖f x‖ := by
    have h := Complex.volume_preserving_equiv_pi.integral_comp'
      (fun y : Coordinates => ‖coordinateFunction f y‖)
    simpa only [coordinateFunction, MeasurableEquiv.symm_apply_apply] using h.symm
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  refine ⟨I, π, hfi, (fun _ _ => hfi.integrableOn), hI, ?_, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    rw [planeCube_volume, planeCube_mass]
    exact ⟨(hbad J hJ).1, (hbad J hJ).2.1⟩
  · intro J hJ
    rw [planeCube_volume, planeCube_mass]
    exact (hbad J hJ).2.2
  · intro x hx
    apply he
    change 4 * a < ‖coordinateFunction f (Complex.measurableEquivPi x)‖
    have hx' : 4 * a < ‖f x‖ := hx
    simpa only [coordinateFunction, MeasurableEquiv.symm_apply_apply] using hx'
  · simpa only [planeCube_volume, hM] using hv
  · intro x hx
    have h := hgood (Complex.measurableEquivPi x) hx
    simpa only [coordinateFunction, MeasurableEquiv.symm_apply_apply] using h

end EulerLean.Euler.CalderonZygmundStopping
