import EulerLean.Vortex.ReferenceMargins

/-! The section separation and frozen relative velocity of the two
neutral dipoles have the same narrow forward cone at entry, pp. 29, 37.
The opening is fixed before the outgoing radius parameter is chosen. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionConeMargins
open Set ConfigurationField GeneralPairs OutgoingAsymptotics NeighborBootstrap

theorem at_section {a K ε : ℝ} {u : ℝ → VortexState} (ha : a < 0) (hK : 1024 ≤ K)
    (hε : 0 < ε) (hεmax : ε ≤ 1/16) (hKε : 4096 ≤ ε*K)
    (hu : ∀ t ∈ Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hf : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2 = 1) (hV : ActualSaddle.V (u 0).1 (u 0).2 = 0)
    (hU : 0 < ActualSaddle.U (u 0).1 (u 0).2) (hC : 0 < Intrinsic.C (u 0).1 (u 0).2)
    (hR : Intrinsic.R (u 0).1 (u 0).2 = 8*K^2) :
    let Y := centralState (u 0).1 (u 0).2
    let y := GeneralPairs.q Y
    let w := -kernel (d₁ Y)+kernel (d₂ Y)
    let e := outDirection u
    ‖e‖=1 ∧ 3*K ≤ inner ℝ y e ∧ 1 ≤ inner ℝ w e ∧ ‖y‖ ≤ 6*K ∧ ‖w‖ ≤ 3 ∧
      |inner ℝ y (perp e)| ≤ (ε/4)*inner ℝ y e ∧
      |inner ℝ w (perp e)| ≤ (ε/4)*inner ℝ w e ∧ ε < min ‖d₁ Y‖ ‖d₂ Y‖/8 := by
  let m := midpoint u 0
  let v := vector u 0
  let e := outDirection u
  let w := -kernel v+kernel (-v)
  have h16 : 16 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have htop := time_estimates ha h16 hu hf hA hV hU hC hR 0 (by simp)
  have hm : ‖m‖ ≤ 3*K := by simpa only [m,add_zero] using htop.2.2.2.1
  have hv1 : 1 ≤ ‖v‖ := by nlinarith only [show 1 ≤ ‖v‖^2 from htop.2.2.2.2.1,norm_nonneg v]
  obtain ⟨_,_,_,he,hlim,htail⟩ := vector_asymptotics ha h16 hu hf hA hV hU hC hR
  have htail₀ : ‖v-perp e‖ ≤ 256/K^2 := by simpa only [v,e,add_zero,hlim] using htail 0 (by simp)
  have hep : ‖perp e‖ = 1 := (norm_perp e).trans he
  have hdot : inner ℝ m v = 1/2 := (Outgoing.pair_geometry (hf 0 ha).1 (hf 0 ha).2.1 hA hV hC).2.2.1
  have hy := (ReferenceMargins.reference_margins ha hK hu hf hA hV hU hC hR).2.2.2.1
  change 3*K ≤ inner ℝ (GeneralPairs.q (centralState (u 0).1 (u 0).2)) e at hy
  rw [ReferenceMargins.central_q] at hy
  change 3*K ≤ inner ℝ (m+m) e at hy
  have hts : |inner ℝ m (perp e-v)| ≤ 768/K := by
    have ht : ‖perp e-v‖ ≤ 256/K^2 := (norm_sub_rev _ _).trans_le htail₀
    calc
      _ ≤ ‖m‖*‖perp e-v‖ := abs_real_inner_le_norm _ _
      _ ≤ (3*K)*(256/K^2) := mul_le_mul hm ht (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hsmall : 768/K ≤ 1 := (div_le_iff₀ hK0).mpr (by linarith)
  have ht : |inner ℝ (m+m) (perp e)| ≤ 3 := by
    rw [inner_sub_right,hdot] at hts
    rw [inner_add_left,abs_le]
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hts.trans hsmall)
    constructor <;> linarith only [hlo,hhi]
  have hk := (norm_kernel_sub_le_of_one_le hv1 hep.ge).trans htail₀
  have heq : w-(e+e) = -(kernel v-kernel (perp e))-(kernel v-kernel (perp e)) := by
    dsimp only [w]
    rw [kernel_neg,kernel_perp_of_unit he]
    abel
  have hw : ‖w-(e+e)‖ ≤ 512/K^2 := by
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    exact (add_le_add hk hk).trans_eq (by ring)
  have hcost : 512/K^2 ≤ ε/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hK0)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hKε hK0.le,hK]
  have hwsmall := hw.trans hcost
  have hp : 1 ≤ inner ℝ w e := (by norm_num : (1:ℝ) ≤ 3/2).trans
    (relative_components_improvement he (hwsmall.trans (by linarith))).1
  have hwt := (abs_real_inner_le_norm (w-(e+e)) (perp e)).trans
    (by simpa only [hep,mul_one] using hwsmall : ‖w-(e+e)‖*‖perp e‖ ≤ ε/4)
  have hzero : inner ℝ (e+e) (perp e)=0 := by rw [inner_add_left,inner_self_perp,add_zero]
  rw [inner_sub_left,hzero,sub_zero] at hwt
  have hwn : ‖w‖ ≤ 3 := by
    have hnorm := (norm_le_norm_sub_add w (e+e)).trans (add_le_add hwsmall (norm_add_le e e))
    rw [show ‖e‖=1 from he] at hnorm
    linarith
  simp only [ReferenceMargins.central_q,ReferenceMargins.central_d₁,ReferenceMargins.central_d₂,norm_neg,min_self]
  change ‖e‖=1 ∧ 3*K ≤ inner ℝ (m+m) e ∧ 1 ≤ inner ℝ w e ∧ ‖m+m‖ ≤ 6*K ∧ ‖w‖ ≤ 3 ∧ _ ∧ _ ∧ ε<‖v‖/8
  refine ⟨he,hy,hp,(norm_add_le m m).trans (by linarith),hwn,ht.trans ?_,
    hwt.trans (le_mul_of_one_le_right (by positivity) hp),by linarith only [hεmax,hv1]⟩
  exact (show 3 ≤ (ε/4)*(3*K) by nlinarith only [hKε]).trans (mul_le_mul_of_nonneg_left hy (by positivity))

end EulerLean.Vortex.SourceSectionConeMargins
