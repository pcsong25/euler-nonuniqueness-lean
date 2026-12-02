import EulerLean.Patch.ShapeStatistic
import EulerLean.Vortex.ChartSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Genuine uniform matching bound for the source shape statistic

Source PDF72–73, Lemma6.9 and (6.20). Starting with the actual A/U/V
bounds in (6.13), nonzero same-sign axes give the stated numerical
ranges A in [1/2,3/2], R in [1/8,6], and both axis norms in [1/32,3].
The nonzero axes are derived from actual physical pair separation in the
final matching theorem, before any positive-branch inverse is used.

The actual X/Y functions are C1 near every point of the fixed compact
numerical region. The primary local-Lipschitz-on-compact theorem gives a
uniform bound even though that region is not convex; no segment through
singular zero axes is used. Absolute values then give the real statistic
bound. Actual division of the two physical half-differences by 2d gives
the exact d inverse factor. Original strength-preserving permutations
only negate either axis and preserve both the region and the statistic.

ONE positive dimensionless constant precedes all d, separation constants,
configurations and permutations. The finite configuration norm on the
right is the actual maximum over its four physical displacement norms.
No coordinate-range, statistic-invariance, derivative-bound, Lipschitz or
matching conclusion is assumed. Actual finite instability families and
the later isolated-observable argument remain separate.
-/

noncomputable section
namespace EulerLean.Patch.ShapeStatisticBounds
open Vortex Intrinsic Set
open scoped Topology

lemma ratio_bounds {X : ℝ} (hX : |X| ≤ 1 / 8) :
    (1 : ℝ) / 2 ≤ inverseRadiusRatio X ∧ inverseRadiusRatio X ≤ 2 := by
  have hx := abs_le.mp hX
  have hslo : (2 : ℝ) ≤ Real.sqrt (X ^ 2 + 4) := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ X ^ 2 + 4 by nlinarith [sq_nonneg X])
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hx2 : X ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (1 : ℝ) / 8 - X by linarith)
      (show 0 ≤ X + (1 : ℝ) / 8 by linarith)]
  have hshi : Real.sqrt (X ^ 2 + 4) ≤ (3 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show X ^ 2 + 4 ≤ (3 : ℝ) ^ 2 by nlinarith)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using h
  unfold inverseRadiusRatio
  constructor <;> linarith

theorem coordinate_ranges {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : |A z w - 1| ≤ 1 / 4)
    (hU : |ActualSaddle.U z w| ≤ 1 / 8)
    (hV : |ActualSaddle.V z w| ≤ 1 / 8) :
    ((1 : ℝ) / 2 ≤ A z w ∧ A z w ≤ 3 / 2) ∧
    ((1 : ℝ) / 8 ≤ R z w ∧ R z w ≤ 6) ∧
    ((1 : ℝ) / 32 ≤ ‖z‖ ∧ ‖z‖ ≤ 3) ∧
    ((1 : ℝ) / 32 ≤ ‖w‖ ∧ ‖w‖ ≤ 3) := by
  have ha := abs_le.mp hA
  have hAlo : (3 : ℝ) / 4 ≤ A z w := by linarith
  have hAhi : A z w ≤ (3 : ℝ) / 2 := by linarith
  have hAp : 0 < A z w := by linarith
  have hRp := R_pos hz hw
  have hX : |ActualSaddle.X z w| ≤ 1 / 8 := by
    have hu := abs_le.mp hU
    have hv := abs_le.mp hV
    simp only [ActualSaddle.U, ActualSaddle.V] at hu hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq := ratio_bounds hX
  have hq0 := (inverseRadiusRatio_pos (ActualSaddle.X z w)).le
  have hqlo : (1 / 2 : ℝ) ^ 2 ≤ inverseRadiusRatio (ActualSaddle.X z w) ^ 2 := by
    nlinarith [sq_nonneg (inverseRadiusRatio (ActualSaddle.X z w) - 1 / 2)]
  have hqhi : inverseRadiusRatio (ActualSaddle.X z w) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith
  have hRident : R z w = A z w * inverseRadiusRatio (ActualSaddle.X z w) ^ 2 := by
    exact (LocalChart.inverseRadius_shapeX (A z w) (R z w) hAp hRp).symm
  have hRlo : (3 : ℝ) / 16 ≤ R z w := by
    rw [hRident]
    nlinarith [mul_nonneg (sub_nonneg.mpr hAlo) hq0,
      mul_le_mul hAlo hqlo (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2) hAp.le]
  have hRhi : R z w ≤ 6 := by
    rw [hRident]
    nlinarith [mul_le_mul hAhi hqhi (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hS0 := S_nonneg z w
  have hSsq := S_sq_eq_A_sq_add_R_sq z w
  have hS : S z w ≤ 7 := by nlinarith [sq_nonneg (A z w), sq_nonneg (R z w)]
  have hz0 := norm_nonneg z
  have hw0 := norm_nonneg w
  have hnormS : S z w = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by simp only [S, Complex.normSq_eq_norm_sq]
  have hzhi : ‖z‖ ≤ 3 := by nlinarith [sq_nonneg ‖w‖]
  have hwhi : ‖w‖ ≤ 3 := by nlinarith [sq_nonneg ‖z‖]
  have hzlo : (1 : ℝ) / 32 ≤ ‖z‖ := by
    have hh : R z w ≤ 6 * ‖z‖ := by dsimp only [R]; nlinarith
    linarith
  have hwlo : (1 : ℝ) / 32 ≤ ‖w‖ := by
    have hh : R z w ≤ 6 * ‖w‖ := by dsimp only [R]; nlinarith
    linarith
  exact ⟨⟨by linarith, hAhi⟩, ⟨by linarith, hRhi⟩, ⟨hzlo, hzhi⟩, ⟨hwlo, hwhi⟩⟩

def axisRegion : Set (Plane × Plane) := {p | (1 : ℝ) / 2 ≤ A p.1 p.2 ∧
  (1 : ℝ) / 32 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 ∧ (1 : ℝ) / 32 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3}

lemma continuous_A : Continuous (fun p : Plane × Plane => A p.1 p.2) := by
  simp only [A,Complex.normSq_eq_norm_sq]
  fun_prop

theorem isCompact_axisRegion : IsCompact axisRegion := by
  have hc : IsClosed axisRegion := by
    exact (isClosed_le continuous_const continuous_A).inter
      ((isClosed_le continuous_const continuous_fst.norm).inter
        ((isClosed_le continuous_fst.norm continuous_const).inter
          ((isClosed_le continuous_const continuous_snd.norm).inter
            (isClosed_le continuous_snd.norm continuous_const))))
  apply ((isCompact_closedBall (0 : Plane) 3).prod (isCompact_closedBall (0 : Plane) 3)).of_isClosed_subset hc
  intro p hp
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2.2.1,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2.2.2.2⟩

theorem contDiffAt_coordinates {p : Plane × Plane} (hA : 0 < A p.1 p.2)
    (hz : p.1 ≠ 0) (hw : p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : Plane × Plane => ActualSaddle.X q.1 q.2) p ∧
      ContDiffAt ℝ 1 (fun q : Plane × Plane => ActualSaddle.Y q.1 q.2) p := by
  have ha : ContDiffAt ℝ 1 (fun q : Plane × Plane => A q.1 q.2) p := by
    simpa only [A,Complex.normSq_eq_norm_sq] using
      (contDiffAt_fst.norm_sq ℝ).sub (contDiffAt_snd.norm_sq ℝ)
  have hr : ContDiffAt ℝ 1 (fun q : Plane × Plane => R q.1 q.2) p := by
    have hz' : ContDiffAt ℝ 1 (fun q : Plane × Plane => ‖q.1‖) p := contDiffAt_fst.norm ℝ hz
    have hw' : ContDiffAt ℝ 1 (fun q : Plane × Plane => ‖q.2‖) p := contDiffAt_snd.norm ℝ hw
    exact (contDiffAt_const.mul hz').mul hw'
  have hb : ContDiffAt ℝ 1 (fun q : Plane × Plane => B q.1 q.2) p := by
    have hh : ContDiffAt ℝ 1 (fun q : Plane × Plane => inner ℝ q.1 q.2) p :=
      contDiffAt_fst.inner ℝ contDiffAt_snd
    simpa only [ShapeStatistic.B_eq_inner] using contDiffAt_const.mul hh
  have hAR := mul_pos hA (R_pos hz hw)
  have hd := (ha.mul hr).sqrt hAR.ne'
  exact ⟨(hr.sub ha).div hd (Real.sqrt_pos.mpr hAR).ne',
    hb.neg.div hd (Real.sqrt_pos.mpr hAR).ne'⟩

theorem exists_pair_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ axisRegion, ∀ q ∈ axisRegion,
    |ShapeStatistic.pairStatistic p.1 p.2-ShapeStatistic.pairStatistic q.1 q.2| ≤ C*dist p q := by
  have hlocal : LocallyLipschitzOn axisRegion
      (fun p : Plane × Plane => (ActualSaddle.X p.1 p.2,ActualSaddle.Y p.1 p.2)) := by
    intro p hp
    have hz : p.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.2.1)
    have hw : p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.2.2.2.1)
    have hs := contDiffAt_coordinates (by linarith only [hp.1]) hz hw
    obtain ⟨K,N,hN,hK⟩ := (hs.1.prodMk hs.2).exists_lipschitzOnWith
    exact ⟨K,N,mem_nhdsWithin_of_mem_nhds hN,hK⟩
  obtain ⟨K,hK⟩ := hlocal.exists_lipschitzOnWith_of_compact isCompact_axisRegion
  refine ⟨1+2*(K : ℝ),by positivity,?_⟩
  intro p hp q hq
  have hh := hK.dist_le_mul p hp q hq
  have hx : |ActualSaddle.X p.1 p.2-ActualSaddle.X q.1 q.2| ≤ (K : ℝ)*dist p q :=
    (le_max_left (dist (ActualSaddle.X p.1 p.2) (ActualSaddle.X q.1 q.2))
      (dist (ActualSaddle.Y p.1 p.2) (ActualSaddle.Y q.1 q.2))).trans hh
  have hy : |ActualSaddle.Y p.1 p.2-ActualSaddle.Y q.1 q.2| ≤ (K : ℝ)*dist p q :=
    (le_max_right (dist (ActualSaddle.X p.1 p.2) (ActualSaddle.X q.1 q.2))
      (dist (ActualSaddle.Y p.1 p.2) (ActualSaddle.Y q.1 q.2))).trans hh
  have hx' := abs_abs_sub_abs_le_abs_sub (ActualSaddle.X p.1 p.2) (ActualSaddle.X q.1 q.2)
  have hy' := abs_abs_sub_abs_le_abs_sub (ActualSaddle.Y p.1 p.2) (ActualSaddle.Y q.1 q.2)
  dsimp only [ShapeStatistic.pairStatistic]
  calc
    _ = |(|ActualSaddle.X p.1 p.2|-|ActualSaddle.X q.1 q.2|)+
        (|ActualSaddle.Y p.1 p.2|-|ActualSaddle.Y q.1 q.2|)| := by congr 1; ring
    _ ≤ |(|ActualSaddle.X p.1 p.2|-|ActualSaddle.X q.1 q.2|)|+
        |(|ActualSaddle.Y p.1 p.2|-|ActualSaddle.Y q.1 q.2|)| := abs_add_le _ _
    _ ≤ _ := by linarith [dist_nonneg (x:=p) (y:=q)]

lemma half_difference_bound {d : ℝ} (hd : 0 < d) (b c : Fin 4 → Plane) (i j : Fin 4) :
    ‖(b i-b j)/((2*d : ℝ) : Plane)-(c i-c j)/((2*d : ℝ) : Plane)‖ ≤ ‖b-c‖/d := by
  have he : (b i-b j)/((2*d : ℝ) : Plane)-(c i-c j)/((2*d : ℝ) : Plane) =
      ((b i-c i)-(b j-c j))/((2*d : ℝ) : Plane) := by ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0 : ℝ)<2*d)]
  calc
    _ ≤ (‖b-c‖+‖b-c‖)/(2*d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (b-c) i) (norm_le_pi_norm (b-c) j))
    _ = _ := by ring

lemma axes_distance_bound {d : ℝ} (hd : 0 < d) (b c : Fin 4 → Plane) :
    dist (ShapeStatistic.positiveAxis d b,ShapeStatistic.negativeAxis d b)
      (ShapeStatistic.positiveAxis d c,ShapeStatistic.negativeAxis d c) ≤ ‖b-c‖/d := by
  rw [Prod.dist_eq]
  simpa only [dist_eq_norm,ShapeStatistic.positiveAxis,ShapeStatistic.negativeAxis] using
    max_le (half_difference_bound hd b c 0 1) (half_difference_bound hd b c 2 3)

lemma mem_axisRegion_of_source {z w : Plane} (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : |A z w - 1| ≤ 1 / 4) (hU : |ActualSaddle.U z w| ≤ 1 / 8)
    (hV : |ActualSaddle.V z w| ≤ 1 / 8) : (z,w) ∈ axisRegion := by
  have hh := coordinate_ranges hz hw hA hU hV
  exact ⟨hh.1.1,hh.2.2.1.1,hh.2.2.1.2,hh.2.2.2.1,hh.2.2.2.2⟩

theorem exists_source_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d →
    ∀ b c : Fin 4 → Plane,
    ShapeStatistic.positiveAxis d b ≠ 0 → ShapeStatistic.negativeAxis d b ≠ 0 →
    |A (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    ShapeStatistic.positiveAxis d c ≠ 0 → ShapeStatistic.negativeAxis d c ≠ 0 →
    |A (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c| ≤ C/d*‖b-c‖ := by
  obtain ⟨C,hC,hL⟩ := exists_pair_lipschitz
  refine ⟨C,hC,?_⟩
  intro d hd b c hbz hbw hbA hbU hbV hcz hcw hcA hcU hcV
  calc
    _ ≤ C*dist (ShapeStatistic.positiveAxis d b,ShapeStatistic.negativeAxis d b)
        (ShapeStatistic.positiveAxis d c,ShapeStatistic.negativeAxis d c) :=
      hL _ (mem_axisRegion_of_source hbz hbw hbA hbU hbV) _
        (mem_axisRegion_of_source hcz hcw hcA hcU hcV)
    _ ≤ C*(‖b-c‖/d) := mul_le_mul_of_nonneg_left (axes_distance_bound hd b c) hC.le
    _ = _ := by ring

lemma mem_axisRegion_permutation (d : ℝ) (b : Fin 4 → Plane) (π : Equiv.Perm (Fin 4))
    (hπ : ∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i)
    (hb : (ShapeStatistic.positiveAxis d b,ShapeStatistic.negativeAxis d b) ∈ axisRegion) :
    (ShapeStatistic.positiveAxis d (fun i => b (π i)),
      ShapeStatistic.negativeAxis d (fun i => b (π i))) ∈ axisRegion := by
  have hs := ShapeStatistic.same_sign_images π hπ
  have hpneg : (b 1-b 0)/((2*d : ℝ) : Plane)= -((b 0-b 1)/((2*d : ℝ) : Plane)) := by ring
  have hnneg : (b 3-b 2)/((2*d : ℝ) : Plane)= -((b 2-b 3)/((2*d : ℝ) : Plane)) := by ring
  rcases hs.1 with ⟨hp0,hp1⟩ | ⟨hp0,hp1⟩ <;>
    rcases hs.2 with ⟨hn2,hn3⟩ | ⟨hn2,hn3⟩ <;>
    simpa only [axisRegion,Set.mem_ofPred_eq,Prod.fst,Prod.snd,ShapeStatistic.positiveAxis,ShapeStatistic.negativeAxis,
      hp0,hp1,hn2,hn3,hpneg,hnneg,A,Complex.normSq_neg,norm_neg] using hb

lemma axes_nonzero_of_separation {d c₀ : ℝ} (hd : 0 < d) (hc : 0 < c₀) (b : Fin 4 → Plane)
    (hs : ∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖b i-b j‖) :
    ShapeStatistic.positiveAxis d b ≠ 0 ∧ ShapeStatistic.negativeAxis d b ≠ 0 := by
  have hden : ((2*d : ℝ) : Plane) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : (0 : ℝ)<2) hd).ne'
  constructor
  · exact div_ne_zero (norm_pos_iff.mp ((mul_pos hc hd).trans_le (hs 0 1 (by decide)))) hden
  · exact div_ne_zero (norm_pos_iff.mp ((mul_pos hc hd).trans_le (hs 2 3 (by decide)))) hden

theorem exists_matching_bound : ∃ C : ℝ, 0 < C ∧ ∀ {d c₀ : ℝ}, 0 < d → 0 < c₀ →
    ∀ b c : Fin 4 → Plane,
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖b i-b j‖) →
    (∀ i j : Fin 4, i ≠ j → c₀*d ≤ ‖c i-c j‖) →
    |A (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d b) (ShapeStatistic.negativeAxis d b)| ≤ 1/8 →
    |A (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)-1| ≤ 1/4 →
    |ActualSaddle.U (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    |ActualSaddle.V (ShapeStatistic.positiveAxis d c) (ShapeStatistic.negativeAxis d c)| ≤ 1/8 →
    ∀ π : Equiv.Perm (Fin 4),
    (∀ i, ConfigurationField.strength (π i)=ConfigurationField.strength i) →
    |ShapeStatistic.statistic d b-ShapeStatistic.statistic d c| ≤ C/d*‖b-(fun i=>c (π i))‖ := by
  obtain ⟨C,hC,hL⟩ := exists_pair_lipschitz
  refine ⟨C,hC,?_⟩
  intro d c₀ hd hc₀ b c hbs hcs hbA hbU hbV hcA hcU hcV π hπ
  have hb0 := axes_nonzero_of_separation hd hc₀ b hbs
  have hc0 := axes_nonzero_of_separation hd hc₀ c hcs
  have hb := mem_axisRegion_of_source hb0.1 hb0.2 hbA hbU hbV
  have hc := mem_axisRegion_permutation d c π hπ (mem_axisRegion_of_source hc0.1 hc0.2 hcA hcU hcV)
  rw [←ShapeStatistic.permutation_invariant d c π hπ]
  calc
    _ ≤ C*dist (ShapeStatistic.positiveAxis d b,ShapeStatistic.negativeAxis d b)
        (ShapeStatistic.positiveAxis d (fun i=>c (π i)),ShapeStatistic.negativeAxis d (fun i=>c (π i))) :=
      hL _ hb _ hc
    _ ≤ C*(‖b-(fun i=>c (π i))‖/d) :=
      mul_le_mul_of_nonneg_left (axes_distance_bound hd b (fun i=>c (π i))) hC.le
    _ = _ := by ring

end EulerLean.Patch.ShapeStatisticBounds
