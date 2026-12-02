import EulerLean.Foundation.LipschitzCurveCauchy
import EulerLean.Foundation.MeasurableContinuousCurves
import EulerLean.Euler.CompositionEstimate
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Complete L1 limits of genuinely measurable whole trajectories

The codomain is the actual Banach space C(I,Plane), with its uniform norm and
Borel sigma algebra. A genuine common bound first gives finite L1 membership.
The exceptional-set integral estimate upgrades whole-curve Cauchy-in-measure
to Cauchy in this COMPLETE L1 space, before every real norm operation.

The finite time-grid theorem derives whole-curve measure control from uniform
control of time evaluations and true common-label temporal Lipschitz bounds.
Completeness then gives a whole-sequence L1 limit. Actual convergence in measure
supplies one strictly increasing subsequence converging in the UNIFORM curve
metric on ONE conull set of labels. The same labels retain the true Lipschitz
bound at EVERY time pair. This is stronger than a family of per-time classes.

No map/flow/ODE is assigned to the limit. Spatial globalization, MP and inverse
identities, and passage of the drift composition in the trajectory equation
remain separate obligations. No inverse-map temporal Lipschitz bound is used.
-/

noncomputable section
namespace EulerLean.Euler.BoundedCurveLimit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

variable {α I : Type*} [MeasurableSpace α] [MetricSpace I] [CompactSpace I]
  [SecondCountableTopology I] {μ : Measure α} [IsFiniteMeasure μ]

local instance : MeasurableSpace C(I,Plane) := borel C(I,Plane)
local instance : BorelSpace C(I,Plane) := ⟨rfl⟩

variable {F : ℕ → α → C(I,Plane)} {B L : ℝ}

theorem memLp_one (hm : ∀ n, Measurable (F n))
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖≤B) (n : ℕ) : MemLp (F n) 1 μ :=
  MemLp.of_bound (hm n).aestronglyMeasurable B (hb n)

theorem l1_cauchy (hB : 0≤B) (hm : ∀ n, Measurable (F n))
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖≤B)
    (hc : ∀ ε>0,∀ η>0,∃ N:ℕ,∀ n≥N,∀ m≥N,
      μ {x | ε<dist (F n x) (F m x)}<ENNReal.ofReal η) :
    CauchySeq (fun n ↦ (memLp_one hm hb n).toLp (F n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  let M : ℝ := (μ univ).toReal
  let ε : ℝ := δ/(4*(M+1))
  let η : ℝ := δ/(4*(2*B+1))
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hε : 0<ε := by dsimp only [ε]; positivity
  have hη : 0<η := by dsimp only [η]; positivity
  obtain ⟨N,hN⟩ := hc ε hε η hη
  refine ⟨N,fun n hn m hmN ↦ ?_⟩
  let S : Set α := {x | ε<‖F n x-F m x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hm n).sub (hm m)).norm
  have hbig : ∀ᵐ x ∂μ, ‖F n x-F m x‖≤2*B := by
    filter_upwards [hb n,hb m] with x hx hy
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have he := eLpNorm_toReal_rpow_le_exceptional_set
    ((hm n).aestronglyMeasurable.sub (hm m).aestronglyMeasurable) hS
    (by norm_num : (0:ℝ)<1) hε.le (by positivity : (0:ℝ)≤2*B)
    (Eventually.of_forall fun x hx ↦ le_of_not_gt hx) hbig
  have hsn : (μ S).toReal<η := ENNReal.toReal_lt_of_lt_ofReal (by
    simpa only [S,dist_eq_norm] using hN n hn m hmN)
  have hfirst : M*ε≤δ/4 := by
    calc
      _ ≤ (M+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = _ := by dsimp only [ε]; field_simp
  have hsecond : (μ S).toReal*(2*B)≤δ/4 := by
    calc
      _ ≤ η*(2*B) := mul_le_mul_of_nonneg_right hsn.le (by positivity)
      _ ≤ η*(2*B+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := by dsimp only [η]; field_simp
  rw [dist_eq_norm,← MemLp.toLp_sub (memLp_one hm hb n) (memLp_one hm hb m),Lp.norm_toLp]
  have he' : (eLpNorm (F n-F m) 1 μ).toReal≤M*ε+(μ S).toReal*(2*B) := by
    simpa only [M,Pi.sub_apply,ENNReal.ofReal_one,Real.rpow_one] using he.2
  exact he'.trans_lt (by linarith)

theorem exists_limit (hB : 0≤B) (hL : 0≤L) (hm : ∀ n, Measurable (F n))
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖≤B)
    (hLip : ∀ n, ∀ᵐ x ∂μ, LipschitzWith L.toNNReal (F n x))
    (hc : ∀ ε>0,∀ η>0,∃ N:ℕ,∀ n≥N,∀ m≥N,∀ t:I,
      μ {x | ε<dist (F n x t) (F m x t)}<ENNReal.ofReal η) :
    ∃ Z : Lp C(I,Plane) 1 μ,
      Tendsto (fun n ↦ (memLp_one hm hb n).toLp (F n)) atTop (𝓝 Z) ∧
      ∃ φ:ℕ→ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ F (φ n) x) atTop (𝓝 (Z x)) ∧ LipschitzWith L.toNNReal (Z x) := by
  have hC := l1_cauchy hB hm hb (LipschitzCurveCauchy.cauchy_in_measure hL hLip hc)
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨φ,hφ,hφZ⟩ := (tendstoInMeasure_of_tendsto_Lp hZ).exists_seq_tendsto_ae
  have heq : ∀ᵐ x ∂μ, ∀ n, (memLp_one hm hb n).toLp (F n) x=F n x :=
    ae_all_iff.mpr (fun n ↦ (memLp_one hm hb n).coeFn_toLp)
  have hLipAll : ∀ᵐ x ∂μ, ∀ n, LipschitzWith L.toNNReal (F n x) := ae_all_iff.mpr hLip
  refine ⟨Z,hZ,φ,hφ,?_⟩
  filter_upwards [hφZ,heq,hLipAll] with x hx hxe hxL
  have hlim : Tendsto (fun n ↦ F (φ n) x) atTop (𝓝 (Z x)) := by
    simpa only [hxe] using hx
  refine ⟨hlim,?_⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  have hs := (continuous_eval_const s).tendsto (Z x) |>.comp hlim
  have ht := (continuous_eval_const t).tendsto (Z x) |>.comp hlim
  exact le_of_tendsto (hs.dist ht) (Eventually.of_forall fun n ↦ (hxL (φ n)).dist_le_mul s t)

end EulerLean.Euler.BoundedCurveLimit
