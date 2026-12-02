import EulerLean.Patch.BootstrapInitialChart

/-! The weighted comparison at the initial endpoint of the common regime.
All coarser disks use their own physical graph, and all phase lifts start
at the original axes. Every actual weighted difference vanishes at entry. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialComparison
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeComparison BootstrapInitialSections
open HierarchySourceCurrentWeightedDefectC1 HierarchyQuietSelectedLowerCoordinateC1
open CircularMultiplier WeightedWienerSpace
variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem phase_data {h : Pair q L N hq} {B₀ ψ : ℝ} {v : VortexState} (hp : Prepared h B₀ v ψ)
    (h3 : 3 ≤ q) (hw : ∀ n, B₀*ReferenceBox.width q L n ≤ 1/16) {n : ℕ} (hn : n < N) :
    PhaseData h n (fun _ _ _ => 0) 0 := by
  intro j mode
  have hj : (j:ℕ) < N := lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hn
  obtain ⟨u,hu,he⟩ := BootstrapInitialChart.prepared_axes hp h3 mode hj.le (Or.inr hj)
  obtain ⟨_,_,_,hP,hA⟩ := BootstrapInitialChart.coordinates (hu.trans (hw j)) he
  refine ⟨continuousOn_const,hA.symm,fun t ht => ?_⟩
  have ht0 := le_antisymm ht.2 ht.1
  subst t
  rw [hP]
  exact he

theorem graph_data {B : Constants} (hB : B.admissible) (h : Pair q L N hq) (n : ℕ) :
    GraphData B h n (fun _ _ _ _ => 0) 0 := by
  intro j i mode
  have hκ : 0 ≤ B.κ/4 := div_nonneg hB.2.2.2.2.2.1.le (by norm_num)
  have hc := congrFun (centers_zero h mode j) i
  have hR : WienerIntrinsicProfile.Represents (a q L j) (tags h mode j i 0) (B.κ/4)
      (center (tags h mode j i 0)) (0 : Space ℤ) := by
    refine ⟨hκ,by simp,by simp,map_zero WienerReality.realLinear,?_⟩
    change tags h mode j i 0 =ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hκ _ _ 0
    rw [WienerInitialPrefix.density_zero hκ (a_pos q L j)]
    rw [show center (tags h mode j i 0) = _ from hc]
    exact tag_zero h mode j i
  refine ⟨hR,?_,?_⟩
  · simpa only [coefficients,lp.coeFn_zero,Pi.zero_apply,div_zero,norm_zero,mul_zero] using
      (summable_zero : Summable (fun _ : ℤ => (0:ℝ)))
  · have hCg := hB.2.2.2.2.1
    simp [coefficients,wienerNorm]
    positivity

theorem same_parameters {h : Pair q L N hq} {B₀ ψ : ℝ} {v : VortexState} (hp : Prepared h B₀ v ψ)
    (h3 : 3 ≤ q) {n : ℕ} (hn : n < N) :
    actualParameters q L (tags h 1) n (fun _ => 0) 0 = actualParameters q L (tags h 0) n (fun _ => 0) 0 := by
  let F := fun γ : FullChartSmooth.AxesOffset =>
    ((Intrinsic.A γ.1.1 γ.1.2,ActualSaddle.U γ.1.1 γ.1.2,ActualSaddle.V γ.1.1 γ.1.2),((0:ℝ),γ.2))
  exact congrArg F (lower_axes hp h3 hn)

theorem coarse_zero {h : Pair q L N hq} {B₀ ψ κ Λ : ℝ} {v : VortexState} (hp : Prepared h B₀ v ψ)
    (h3 : 3 ≤ q) {n : ℕ} (hn : n < N) :
    coordinateMaximum q L κ Λ (tags h) n (fun _ _ _ => 0) (fun _ _ _ _ => 0) 0 = 0 := by
  let b := fun mode k i => center (tags h mode k i 0)
  have hD {k : ℕ} (hk : k < N) : HierarchyAlignedPositions.centerDifference b k = 0 := by
    have he : b 1 k = b 0 k := by
      change centers h 1 k 0 = centers h 0 k 0
      rw [centers_zero,centers_zero]
      exact funext (prepared_lower_centers hp hk)
    simp [HierarchyAlignedPositions.centerDifference,HierarchyAlignedPositions.center,he]
  have hc (j : Fin n) : HierarchyAlignedPositions.alignedCenterDifference L b n j=0 := by
    simp [HierarchyAlignedPositions.alignedCenterDifference,hD hn,hD (j.isLt.trans hn)]
  have hP (j : Fin n) := same_parameters hp h3 (j.isLt.trans hn)
  simp only [coordinateMaximum,show (fun mode k i => center (tags h mode k i 0))=b from rfl,
    hc,hP,sub_self,norm_zero,Real.toNNReal_zero,coefficients,wienerNorm,lp.coeFn_zero,Pi.zero_apply,
    mul_zero,tsum_zero,←bot_eq_zero,Finset.sup_bot,max_self]
  rfl

theorem comparison {h : Pair q L N hq} {C : BootstrapRegimeGeometry.Constants}
    {B : Constants} {ψ : ℝ} {v : VortexState} (hp : Prepared h C.BRef v ψ) (h3 : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hpos : C.positive) (hB : B.admissible)
    (hw : ∀ n, C.BRef*ReferenceBox.width q L n ≤ 1/16) : Comparison C B h 0 := by
  refine ⟨hB,fun n hn => ⟨fun _ _ _ => 0,fun _ _ _ _ => 0,?_⟩⟩
  intro te t ht hactive
  have ht0 := le_antisymm ht.2 ht.1
  subst t
  have hte := (section_mem (q:=q) (L:=L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) (le_refl (0:ℝ))
    (tags h) (N-(n+1))).2 te (by simpa only [outgoing,if_pos (show n+1 ≤ N from hn)] using hactive.2.1)
  have hzero := le_antisymm hte.2 hte.1
  subst te
  let Φ : Phases n := fun _ _ _ => 0
  let G : Graphs n := fun _ _ _ _ => 0
  have hD : ReceiverFineWeightedIntegral.actualDifference q L 0 n (tags h) Φ 0 = 0 := by
    simp only [ReceiverFineWeightedIntegral.actualDifference,SourceNormalizationJetsC1.time,mul_zero,zero_add,Φ,
      same_parameters hp h3 hn,sub_self]
  have hCo := coarse_zero (κ:=B.κ) (Λ:=B.Λ) hp h3 hn
  have hE : ReceiverMaterialSupremum.errors (epsilon q L n)
      (ReceiverMaterialSupremum.components q L B.κ B.Λ 0 0 n (tags h) Φ G (rate h 0 n Φ)) = 0 := by
    change coordinateMaximum q L B.κ B.Λ (tags h) n Φ G 0 = 0 at hCo
    simp [ReceiverMaterialSupremum.errors,ReceiverMaterialSupremum.components,ReceiverMaterialSupremum.weightedNorm,
      SourceNormalizationJetsC1.time,hD,hCo]
  change At C B h n Φ G 0 0
  simp only [At,sub_self,zero_div,hE,hD]
  have hadm := hB
  obtain ⟨hcw,hCW,hCE,hCθ,_,_,_,_,hsEnt,hCsched,hCclock⟩ := hB
  have hℓ := ell_nonneg h3 hL n
  have hL₀ := (L_pos_of_log_eight_le hL).le
  refine ⟨phase_data hp h3 hw hn,fun u hu => ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [le_antisymm hu.2 hu.1] using graph_data (B:=B) hadm h n
  · simp
  · simp
  · simp
  · change |(0:ℝ)| ≤ C.hStar
    simpa using hpos.2.2.1.le
  · have hw₀ := hcw.trans hCW
    simpa using (show 0 ≤ 2*B.Cw by positivity)
  · simp
  · change 0 ≤ 2*_*(epsilon q L n+(eta q L n)^2)*(1+0)
    positivity [Scales.epsilon_pos (L_pos_of_log_eight_le hL) q n]
  · change 0 ≤ 2*_*(epsilon q L n+(eta q L n)^2)*(1+0)
    positivity [Scales.epsilon_pos (L_pos_of_log_eight_le hL) q n]
  · exact fun hh => (hsEnt.not_ge hh).elim
  · positivity
  · positivity [timeRatio_pos q L n]

end EulerLean.Patch.BootstrapInitialComparison
