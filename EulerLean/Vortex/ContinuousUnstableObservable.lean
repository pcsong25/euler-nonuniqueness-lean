import EulerLean.Vortex.ActualSaddle
import EulerLean.Vortex.ChartBounds

/-!+# A continuous observable for the actual unstable coordinate

Source PDF pp.12,68--69. The literal U has a square-root denominator
that may vanish after an arbitrary chart exit. This auxiliary observable
is globally continuous and equals the ORIGINAL U on a genuine open
neighborhood of the entire source box. Its numerator, half-axes and signs
are literal; the cutoff never changes U in the controlled region.
This proves no family continuity, first exit, quiet selection or crossing.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ContinuousUnstableObservable
open Intrinsic Filter Set
open scoped Topology

def value (p : Plane × Plane) : ℝ :=
  (R p.1 p.2 - A p.1 p.2 + B p.1 p.2) /
    Real.sqrt (max (1/4 : ℝ) (A p.1 p.2 * R p.1 p.2))

private theorem continuous_product :
    Continuous (fun p : Plane × Plane => A p.1 p.2 * R p.1 p.2) := by
  unfold A R
  fun_prop

theorem continuous_value : Continuous value := by
  have hnum : Continuous (fun p : Plane × Plane => R p.1 p.2 - A p.1 p.2 + B p.1 p.2) := by
    unfold R A B
    fun_prop
  have hden : Continuous (fun p : Plane × Plane =>
      Real.sqrt (max (1/4 : ℝ) (A p.1 p.2 * R p.1 p.2))) :=
    (continuous_const.max continuous_product).sqrt
  apply hnum.div hden
  intro p
  exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ _)))

theorem eq_actualU {p : Plane × Plane} (h : (1/4 : ℝ) ≤ A p.1 p.2 * R p.1 p.2) :
    value p = ActualSaddle.U p.1 p.2 := by
  unfold value ActualSaddle.U ActualSaddle.X ActualSaddle.Y
  rw [max_eq_right h]
  ring

theorem eventuallyEq_actualU {p : Plane × Plane} (h : (1/4 : ℝ) < A p.1 p.2 * R p.1 p.2) :
    value =ᶠ[𝓝 p] (fun q => ActualSaddle.U q.1 q.2) := by
  have hopen : IsOpen {q : Plane × Plane | (1/4 : ℝ) < A q.1 q.2 * R q.1 q.2} :=
    isOpen_lt continuous_const continuous_product
  filter_upwards [hopen.mem_nhds h] with q hq
  exact eq_actualU hq.le

theorem source_box_margin (a u v θ : ℝ) (ha : |a-1|≤1/16) (hu : |u|≤1/16) (hv : |v|≤1/16) :
    let p := Reconstruction.fromSaddle a u v θ
    (105/128 : ℝ) ≤ A p.1 p.2 * R p.1 p.2 := by
  have ha0 : 0<a := by linarith [(abs_le.mp ha).1]
  have hlo : (15/16 : ℝ)≤a := by linarith [(abs_le.mp ha).1]
  have hxy := ChartBounds.linear_saddle_bounds u v hu hv
  have hr := (ChartBounds.inverseRadius_bounds a ((u+v)/2) ha hxy.1).1
  have hr0 := inverseRadius_pos a ((u+v)/2) ha0
  dsimp only [Reconstruction.fromSaddle]
  rw [Reconstruction.intrinsic_A _ _ _ _ ha0 hr0, Reconstruction.intrinsic_R _ _ _ _ ha0 hr0]
  have hh := mul_le_mul hlo hr (by norm_num : (0:ℝ)≤7/8) ha0.le
  norm_num at hh ⊢
  exact hh

theorem source_box_eventuallyEq (a u v θ : ℝ) (ha : |a-1|≤1/16) (hu : |u|≤1/16) (hv : |v|≤1/16) :
    value =ᶠ[𝓝 (Reconstruction.fromSaddle a u v θ)] (fun q => ActualSaddle.U q.1 q.2) := by
  apply eventuallyEq_actualU
  have hh := source_box_margin a u v θ ha hu hv
  dsimp only at hh
  linarith only [hh]

end EulerLean.Vortex.ContinuousUnstableObservable
