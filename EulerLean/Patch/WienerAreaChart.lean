/-
Actual area-coordinate W1 chart, source PDF84. The map g minus one half
of the high square of the SAME radial chart maps the actual closed ball
norm(v)<=2norm(g) to itself and is contracting there. The primary Banach
construction gives the selected coordinate, with derived high/low laws.
The physical area variable is literally shape+shape^2/2 with genuine
weighted convolution. Its high part is g; its low correction is at most
12norm(g)^2 and has difference bound20(norm(g)+norm(h))norm(g-h).
All smallness is W1, norm(g)<=1/64; no higher regularity, inverse identity,
area fixed point or desired chart property is assumed. Reality/physical
patches and the SAME chart's higher-order regularity are separate bridges.
-/
import EulerLean.Patch.WienerChartTame

noncomputable section
namespace EulerLean.Patch.WienerAreaChart
open Set Metric WeightedWienerSpace WienerProjections WienerLowChart WienerLowChartStability
open scoped NNReal Topology
local notation "E" => Space ℤ
variable {ρ : ℝ} (hρ : 0 ≤ ρ)

def shape (v : E) : E := v+chart hρ 1 v

def area (v : E) : E := shape hρ v+(1/2:ℂ) • square hρ 1 (shape hρ v)

def phi (g v : E) : E := g-(1/2:ℂ) • high (square hρ 1 (shape hρ v))

theorem norm_high_le (x : E) : ‖high x‖ ≤ ‖x‖ := norm_mask_le lowSetᶜ x

theorem shape_bounds (v : E) (hv : ‖v‖ ≤ 1/16) :
    ‖shape hρ v‖ ≤ (9/8:ℝ)*‖v‖ ∧ ‖shape hρ v‖ ≤ 1/8 :=
  norm_add_le_small v (chart hρ 1 v) hv (chart_spec hρ 1 v hv).1

theorem shape_difference (v w : E) (hv : ‖v‖ ≤ 1/16) (hw : ‖w‖ ≤ 1/16) :
    ‖shape hρ v-shape hρ w‖ ≤ (3/2:ℝ)*‖v-w‖ := by
  have hC := chart_tame hρ 1 v w hv hw
  have hs := mul_le_mul_of_nonneg_right (show ‖v‖+‖w‖ ≤ (1/8:ℝ) by linarith only [hv,hw])
    (norm_nonneg (v-w))
  have he : shape hρ v-shape hρ w = (v-w)+(chart hρ 1 v-chart hρ 1 w) := by unfold shape; abel
  rw [he]
  have hb := norm_add_le (v-w) (chart hρ 1 v-chart hρ 1 w)
  nlinarith only [hb,hC,hs]

theorem norm_phi_sub_input (g v : E) :
    ‖phi hρ g v-g‖ ≤ (1/2:ℝ)*‖shape hρ v‖^2 := by
  have he : phi hρ g v-g = -(1/2:ℂ) • high (square hρ 1 (shape hρ v)) := by unfold phi; module
  rw [he,norm_smul]
  norm_num only [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left ((norm_high_le _).trans (norm_square_le hρ 1 _)) (by norm_num)

theorem phi_maps_ball (g : E) (hg : ‖g‖ ≤ 1/64) :
    MapsTo (phi hρ g) (closedBall 0 (2*‖g‖)) (closedBall 0 (2*‖g‖)) := by
  intro v hv
  rw [mem_closedBall_zero_iff] at hv ⊢
  have hvsmall : ‖v‖ ≤ 1/16 := by linarith only [hg,hv]
  have hsh := (shape_bounds hρ v hvsmall).1
  have hshg : ‖shape hρ v‖ ≤ (9/4:ℝ)*‖g‖ := by linarith only [hsh,hv]
  have hsq := pow_le_pow_left₀ (norm_nonneg (shape hρ v)) hshg 2
  have hsmall := mul_le_mul_of_nonneg_right hg (norm_nonneg g)
  have hb := norm_phi_sub_input hρ g v
  have ha := norm_add_le (phi hρ g v-g) g
  rw [sub_add_cancel] at ha
  nlinarith only [hb,ha,hsq,hsmall,norm_nonneg g]

theorem phi_difference (g v w : E) :
    phi hρ g v-phi hρ g w = -(1/2:ℂ) • high
      (square hρ 1 (shape hρ v)-square hρ 1 (shape hρ w)) := by
  simp only [phi,map_sub,smul_sub]
  module

theorem contraction_bound (g v w : E) (hv : ‖v‖ ≤ 1/16) (hw : ‖w‖ ≤ 1/16) :
    ‖phi hρ g v-phi hρ g w‖ ≤ (1/2:ℝ)*‖v-w‖ := by
  have hV := (shape_bounds hρ v hv).2
  have hW := (shape_bounds hρ w hw).2
  have hD := shape_difference hρ v w hv hw
  have hS := norm_square_sub_le hρ 1 (shape hρ v) (shape hρ w)
  rw [phi_difference,norm_smul]
  norm_num only [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
  have hb := (norm_high_le _).trans hS
  have hprod := mul_le_mul (show ‖shape hρ v‖+‖shape hρ w‖ ≤ (1/4:ℝ) by linarith only [hV,hW])
    hD (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
  nlinarith only [hb,hprod,norm_nonneg (v-w)]

theorem exists_unique_fixedPoint (g : E) (hg : ‖g‖ ≤ 1/64) :
    ∃ v : E, ‖v‖ ≤ 2*‖g‖ ∧ phi hρ g v=v ∧
      ∀ w : E, ‖w‖ ≤ 2*‖g‖ → phi hρ g w=w → w=v := by
  let S : Set E := closedBall 0 (2*‖g‖)
  have hmaps : MapsTo (phi hρ g) S S := phi_maps_ball hρ g hg
  have hC : ContractingWith (1/2:ℝ≥0) (hmaps.restrict (phi hρ g) S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun v w => ?_)⟩
    change dist (phi hρ g v) (phi hρ g w) ≤ ((1/2:ℝ≥0):ℝ)*dist (v:E) (w:E)
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [dist_eq_norm,dist_eq_norm]
    exact contraction_bound hρ g v w
      (by have h := mem_closedBall_zero_iff.mp v.2; dsimp [S] at h; linarith only [h,hg])
      (by have h := mem_closedBall_zero_iff.mp w.2; dsimp [S] at h; linarith only [h,hg])
  have hz : (0:E) ∈ S := by rw [mem_closedBall_zero_iff]; simp only [norm_zero]; positivity
  obtain ⟨v,hv,hfix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hC hz (edist_ne_top _ _)
  have hv' := mem_closedBall_zero_iff.mp hv
  have hfix' : phi hρ g v=v := hfix
  refine ⟨v,hv',hfix',?_⟩
  intro w hw hfw
  have hcon := contraction_bound hρ g w v (by linarith only [hw,hg]) (by linarith only [hv',hg])
  rw [hfw,hfix'] at hcon
  have hnorm : ‖w-v‖=0 := by nlinarith only [hcon,norm_nonneg (w-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

def coordinate (g : E) : E :=
  if hg : ‖g‖ ≤ 1/64 then Classical.choose (exists_unique_fixedPoint hρ g hg) else 0

theorem coordinate_spec (g : E) (hg : ‖g‖ ≤ 1/64) :
    ‖coordinate hρ g‖ ≤ 2*‖g‖ ∧ phi hρ g (coordinate hρ g)=coordinate hρ g ∧
      ∀ w : E, ‖w‖ ≤ 2*‖g‖ → phi hρ g w=w → w=coordinate hρ g := by
  rw [coordinate,dif_pos hg]
  exact Classical.choose_spec (exists_unique_fixedPoint hρ g hg)

theorem coordinate_low (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    low (coordinate hρ g)=0 := by
  rw [← (coordinate_spec hρ g hg).2.1]
  simp only [phi,map_sub,map_smul,hhigh,low_high_zero,smul_zero,sub_zero]

theorem high_area (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    high (area hρ (coordinate hρ g))=g := by
  have hv := coordinate_spec hρ g hg
  have hsmall : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hv.1,hg]
  have hh := (chart_source_constraints hρ 1 (coordinate hρ g) hsmall (coordinate_low hρ g hg hhigh)).1
  change high (shape hρ (coordinate hρ g))=coordinate hρ g at hh
  simp only [area,map_add,map_smul,hh]
  have he := hv.2.1
  unfold phi at he
  exact (sub_eq_iff_eq_add.mp he).symm


theorem coordinate_quadratic (g : E) (hg : ‖g‖ ≤ 1/64) :
    ‖coordinate hρ g-g‖ ≤ 3*‖g‖^2 := by
  have hv := coordinate_spec hρ g hg
  have hsmall : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hv.1,hg]
  have hsh := (shape_bounds hρ (coordinate hρ g) hsmall).1
  have hshg : ‖shape hρ (coordinate hρ g)‖ ≤ (9/4:ℝ)*‖g‖ := by linarith only [hsh,hv.1]
  have hsq := pow_le_pow_left₀ (norm_nonneg (shape hρ (coordinate hρ g))) hshg 2
  have hb := norm_phi_sub_input hρ g (coordinate hρ g)
  rw [hv.2.1] at hb
  nlinarith only [hb,hsq,sq_nonneg ‖g‖]

theorem coordinate_difference (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64) :
    ‖coordinate hρ g-coordinate hρ h‖ ≤ 2*‖g-h‖ := by
  have hv := coordinate_spec hρ g hg
  have hw := coordinate_spec hρ h hh
  have hc := contraction_bound hρ h (coordinate hρ g) (coordinate hρ h)
    (by linarith only [hv.1,hg]) (by linarith only [hw.1,hh])
  have he : coordinate hρ g-coordinate hρ h = (g-h)+
      (phi hρ h (coordinate hρ g)-phi hρ h (coordinate hρ h)) := by
    calc
      _ = phi hρ g (coordinate hρ g)-phi hρ h (coordinate hρ h) := by rw [hv.2.1,hw.2.1]
      _ = _ := by unfold phi; abel
  have hn := norm_add_le (g-h)
    (phi hρ h (coordinate hρ g)-phi hρ h (coordinate hρ h))
  rw [← he] at hn
  nlinarith only [hn,hc]

def correction (g : E) : E := low (area hρ (coordinate hρ g))

theorem correction_low (g : E) : low (correction hρ g)=correction hρ g := low_idempotent _

theorem area_eq_input_add_correction (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    area hρ (coordinate hρ g)=g+correction hρ g := by
  have he := low_add_high (area hρ (coordinate hρ g))
  rw [high_area hρ g hg hhigh] at he
  exact he.symm.trans (add_comm _ _)

theorem correction_bound (g : E) (hg : ‖g‖ ≤ 1/64) (hhigh : low g=0) :
    ‖correction hρ g‖ ≤ 12*‖g‖^2 := by
  have hv := coordinate_spec hρ g hg
  have hvsmall : ‖coordinate hρ g‖ ≤ 1/16 := by linarith only [hv.1,hg]
  have hC := chart_spec hρ 1 (coordinate hρ g) hvsmall
  have hlowshape : low (shape hρ (coordinate hρ g))=chart hρ 1 (coordinate hρ g) := by
    simp only [shape,map_add,coordinate_low hρ g hg hhigh,hC.2.1,zero_add]
  have he : correction hρ g=chart hρ 1 (coordinate hρ g)+
      (1/2:ℂ) • low (square hρ 1 (shape hρ (coordinate hρ g))) := by
    simp only [correction,area,map_add,map_smul,hlowshape]
  have hsh := (shape_bounds hρ (coordinate hρ g) hvsmall).1
  have hsq := pow_le_pow_left₀ (norm_nonneg (shape hρ (coordinate hρ g))) hsh 2
  have hvsq := pow_le_pow_left₀ (norm_nonneg (coordinate hρ g)) hv.1 2
  have hls : ‖low (square hρ 1 (shape hρ (coordinate hρ g)))‖ ≤ ‖shape hρ (coordinate hρ g)‖^2 :=
    (norm_mask_le lowSet _).trans (norm_square_le hρ 1 _)
  rw [he]
  have hb := norm_add_le (chart hρ 1 (coordinate hρ g))
    ((1/2:ℂ) • low (square hρ 1 (shape hρ (coordinate hρ g))))
  rw [norm_smul] at hb
  norm_num only [norm_div,norm_one,Complex.norm_ofNat] at hb
  nlinarith only [hb,hC.1,hsq,hvsq,hls,sq_nonneg ‖g‖]


theorem low_area_difference (v w : E) (hv : ‖v‖ ≤ 1/16) (hw : ‖w‖ ≤ 1/16)
    (hvl : low v=0) (hwl : low w=0) :
    ‖low (area hρ v)-low (area hρ w)‖ ≤ 5*(‖v‖+‖w‖)*‖v-w‖ := by
  have hV := shape_bounds hρ v hv
  have hW := shape_bounds hρ w hw
  have hD := shape_difference hρ v w hv hw
  have hC := chart_tame hρ 1 v w hv hw
  have hlv : low (shape hρ v)=chart hρ 1 v := by
    simp only [shape,map_add,hvl,(chart_spec hρ 1 v hv).2.1,zero_add]
  have hlw : low (shape hρ w)=chart hρ 1 w := by
    simp only [shape,map_add,hwl,(chart_spec hρ 1 w hw).2.1,zero_add]
  have he : low (area hρ v)-low (area hρ w) = (chart hρ 1 v-chart hρ 1 w)+
      (1/2:ℂ) • low (square hρ 1 (shape hρ v)-square hρ 1 (shape hρ w)) := by
    simp only [area,map_add,map_smul,map_sub,hlv,hlw,smul_sub]
    abel
  have hP : ‖low (square hρ 1 (shape hρ v)-square hρ 1 (shape hρ w))‖ ≤
      (‖shape hρ v‖+‖shape hρ w‖)*‖shape hρ v-shape hρ w‖ :=
    (norm_mask_le lowSet _).trans (norm_square_sub_le hρ 1 _ _)
  have hb := mul_le_mul (add_le_add hV.1 hW.1) hD (norm_nonneg _)
    (by positivity : 0 ≤ (9/8:ℝ)*‖v‖+(9/8:ℝ)*‖w‖)
  rw [he]
  have ha := norm_add_le (chart hρ 1 v-chart hρ 1 w)
    ((1/2:ℂ) • low (square hρ 1 (shape hρ v)-square hρ 1 (shape hρ w)))
  rw [norm_smul] at ha
  norm_num only [norm_div,norm_one,Complex.norm_ofNat] at ha
  have hn := mul_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg w)) (norm_nonneg (v-w))
  nlinarith only [ha,hP,hb,hC,hn]

theorem correction_difference (g h : E) (hg : ‖g‖ ≤ 1/64) (hh : ‖h‖ ≤ 1/64)
    (hgl : low g=0) (hhl : low h=0) :
    ‖correction hρ g-correction hρ h‖ ≤ 20*(‖g‖+‖h‖)*‖g-h‖ := by
  have hv := coordinate_spec hρ g hg
  have hw := coordinate_spec hρ h hh
  have hc := low_area_difference hρ (coordinate hρ g) (coordinate hρ h)
    (by linarith only [hv.1,hg]) (by linarith only [hw.1,hh])
    (coordinate_low hρ g hg hgl) (coordinate_low hρ h hh hhl)
  have hb := mul_le_mul (add_le_add hv.1 hw.1) (coordinate_difference hρ g h hg hh)
    (norm_nonneg _) (by positivity : 0 ≤ 2*‖g‖+2*‖h‖)
  have hbb : 5*(‖coordinate hρ g‖+‖coordinate hρ h‖)*‖coordinate hρ g-coordinate hρ h‖ ≤
      20*(‖g‖+‖h‖)*‖g-h‖ := by nlinarith only [hb]
  exact hc.trans hbb

end EulerLean.Patch.WienerAreaChart
