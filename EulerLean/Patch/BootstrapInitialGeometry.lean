import EulerLean.Patch.BootstrapInitialPatches
import EulerLean.Patch.BootstrapInitialChart
import EulerLean.Patch.BootstrapPairImpulseGeometry

/-! Simultaneous geometric bounds at time zero on the original finite pair.
The finest triggered disks occupy the pair stage. All other configurations
occupy the small chart. No finite receiver has a positive crossing yet. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialGeometry
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales GeneralPairs
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapInitialSections
open HierarchySourceCurrentWeightedDefectC1
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem finest {C : Constants} {r : Reference} {h : Pair q L N hq} {ψ : ℝ}
    (h3 : 3 ≤ q) (hv : r.valid C) (hp : Prepared h C.BRef (r.orbit r.Ta) ψ) (hη : eta q L N < C.ε₀/8) :
    PairBounds C h (Circle.exp ψ*r.baseDirection) N 0 0 ∧ ∀ i : Fin 4,
      SourceEssentialSupport.essentialSupport (tags h 1 N i 0) ⊆
        Metric.ball (CorrectedEnergyStatic.center (tags h 1 N i 0)) (pairRadius h N 0*d q L N) := by
  let b := BootstrapFinitePair.centers h 1 N 0
  let z := r.config r.Ta
  let ρ := Circle.exp ψ
  let dₙ := d q L N
  have hd : 0 < dₙ := d_pos q L N
  have hvalid := hv
  obtain ⟨hpos,_,_,_,_,_,_,_,_,_,_,_,_,hcone⟩ := hvalid
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,hχ,_,_,hc,hC,hε⟩ := hpos
  have hm := matched hv hp h3
  have ho := (top_pair (q:=q) (L:=L) (H:=0) (hStar:=C.hStar) (Rout:=C.Rout) N (tags h) (le_refl (0:ℝ))).2.1
  have hlen := hm.2.2 N le_rfl 0 ho
  change C.ε₀ < min ‖d₁ b‖ ‖d₂ b‖/(8*dₙ) at hlen
  have hrad : eta q L N < pairRadius h N 0 := by
    change _ < min ‖d₁ b‖ ‖d₂ b‖/(64*dₙ)
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [(lt_div_iff₀ (by positivity)).mp hlen,mul_lt_mul_of_pos_right hη hd]
  have hQ : GeneralPairs.q b = dₙ • rotation ρ (GeneralPairs.q z) := by
    dsimp only [b]
    rw [top_physical hp]
    simp only [GeneralPairs.q,m₁,m₂,rotation_apply,Complex.real_smul,z,Reference.config,ρ,dₙ]
    ring
  have hdir : ((Circle.exp ψ*r.baseDirection : Circle) : Plane) = rotation ρ (r.baseDirection : Plane) := rfl
  have hdot := hcone.1
  have hnorm := (div_le_iff₀ hK).mp hcone.2.2.1
  have ht := hcone.2.2.2.2.1
  change |inner ℝ (GeneralPairs.q z) (perp (r.baseDirection:Plane))| ≤ C.ε₀/4*inner ℝ (GeneralPairs.q z) (r.baseDirection:Plane) at ht
  have hdot₀ : 0 ≤ inner ℝ (GeneralPairs.q z) (r.baseDirection:Plane) := (by positivity : 0 ≤ 4*C.c₀*C.Kout).trans hdot
  refine ⟨?_,fun i => ?_⟩
  · unfold PairBounds
    dsimp only
    simp only [sub_self,mul_zero,add_zero,norm_zero,BootstrapPairImpulseGeometry.finest_offset h3 hm]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change C.c₀*(C.Kout*dₙ) ≤ inner ℝ (GeneralPairs.q b) _
      rw [hQ,hdir,real_inner_smul_left,LinearIsometryEquiv.inner_map_map]
      nlinarith only [mul_le_mul_of_nonneg_left hdot hd.le,mul_pos (mul_pos hc hK) hd]
    · change ‖GeneralPairs.q b‖ ≤ C.C₀*(C.Kout*dₙ)
      rw [hQ,norm_smul,Real.norm_of_nonneg hd.le,LinearIsometryEquiv.norm_map]
      nlinarith only [mul_le_mul_of_nonneg_left hnorm hd.le,mul_pos (mul_pos hC hK) hd]
    · change |inner ℝ (GeneralPairs.q b) (perp ((Circle.exp ψ*r.baseDirection : Circle) : Plane))| ≤
        C.ε₀*inner ℝ (GeneralPairs.q b) ((Circle.exp ψ*r.baseDirection : Circle) : Plane)
      rw [hQ,hdir,RotationNormalization.perp_rotation,real_inner_smul_left,real_inner_smul_left,
        LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,abs_mul,abs_of_pos hd]
      nlinarith only [mul_le_mul_of_nonneg_left ht hd.le,mul_nonneg (mul_nonneg hd.le hε.le) hdot₀]
    · positivity
    · positivity
    · positivity [Scales.h_pos L,R_pos L N]
  · rw [BootstrapInitialPatches.support,show CorrectedEnergyStatic.center (tags h 1 N i 0) = _
      from congrFun (centers_zero h 1 N) i]
    apply Metric.closedBall_subset_ball
    change dₙ*eta q L N < pairRadius h N 0*dₙ
    linarith only [mul_lt_mul_of_pos_right hrad hd]

theorem eventually_geometry {q : ℝ} (h3 : 3 ≤ q) {C : Constants} {r : Reference} (hv : r.valid C)
    (hpatch : ∀ st, 1 ≤ C.patchAllowance st) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {ψ : ℝ},
      Prepared h C.BRef (r.orbit r.Ta) ψ → Geometry C h 0 r.orbit (fun _ => Circle.exp ψ*r.baseDirection) := by
  obtain ⟨hloc,_,hU,_,hc,_,_,_,_,_,_,_,_,_,_,hB,_,_,hε⟩ := hv.1
  filter_upwards [BootstrapInitialPatches.eventually_macro h3 hB.le hloc (r.orbit r.Ta),
    SourceEtaSmall.eventually_all_small h3 (lt_min (by positivity : 0<C.cstar/32) (by positivity : 0<C.ε₀/8)),
    ReferenceBox.eventually_all_small h3 hB.le (lt_min (by norm_num : (0:ℝ)<1/16) (by positivity : 0<2*C.hStar))]
    with L hmacro hsmall hw
  intro N hq₀ h ψ hp
  refine ⟨by simp,hv.1,?_⟩
  intro mode n hn t ht
  have hzero := le_antisymm ht.2 ht.1
  subst t
  have hη := hsmall.2 n
  have hchart : inStage q L N n 0 C.hStar C.Rout (tags h) mode .chart 0 → mode=0 ∨ n<N :=
    fun hh => hh.imp_right And.left
  have harc : ¬inStage q L N n 0 C.hStar C.Rout (tags h) mode .arc 0 := by
    rintro ⟨_,hlt,⟨ts,_,hit⟩,_⟩
    rw [(ordinary hp h3 hU hlt).1] at hit
    contradiction
  have hcore (i : Fin 4) : SourceEssentialSupport.essentialSupport (tags h mode n i 0) ⊆
      Metric.ball (CorrectedEnergyStatic.center (tags h mode n i 0)) ((C.cstar/32)*d q L n) := by
    rw [BootstrapInitialPatches.support,show CorrectedEnergyStatic.center (tags h mode n i 0)=_
      from congrFun (centers_zero h mode n) i]
    apply Metric.closedBall_subset_ball
    exact (mul_comm _ _).trans_lt (mul_lt_mul_of_pos_right (hη.2.1.trans_le (min_le_left _ _)) (d_pos q L n))
  refine ⟨?_,hmacro hp mode n hn,?_,fun _ => hcore,?_,fun hs => (harc hs).elim,?_⟩
  · rw [zero_div]
    positivity [eta_pos q L n]
  · intro st _ i
    rw [zero_div]
    exact (BootstrapInitialPatches.quantity h mode n i hη.2.2.le).trans (by linarith only [hpatch st])
  · intro hs
    exact BootstrapInitialChart.chart hv.1 hp h3 (fun k => (hw.2 k).le) mode hn (hchart hs)
  · rintro ⟨hm,_,_,_⟩ to_ hout
    subst mode
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [(ordinary hp h3 hU hlt).2] at hout
      contradiction
    · have ho := (top_pair (q:=q) (L:=L) (H:=0) (hStar:=C.hStar) (Rout:=C.Rout) n (tags h) (le_refl (0:ℝ))).2.1
      have he := Option.some.inj (hout.symm.trans ho)
      subst to_
      exact finest h3 hv hp (hη.2.1.trans_le (min_le_right _ _))

end EulerLean.Patch.BootstrapInitialGeometry
