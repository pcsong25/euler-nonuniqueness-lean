import EulerLean.Patch.BootstrapOriginalLowerData
import EulerLean.Patch.BootstrapCoarserGraphRows
import EulerLean.Patch.BootstrapInitialSections
import EulerLean.Patch.PresectionEntryDiscrepancy

/-! The pre-entry comparison begins with zero discrepancy for every
ordinary receiver on its two original prepared histories. The two lifted
phases may have any common initial angle. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserInitialDiscrepancy
open Set MeasureTheory Euler Vortex Scales ConfigurationField CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41 BootstrapRegimeComparison
open BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1
open WeightedWienerSpace CircularMultiplier

theorem initial_of_matching {q L T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {K:Parameters} {hκ:0<κ}
    {G:Graphs n} {Φ:Phases n} (h3:3≤q) (hmatch:BootstrapOriginalLowerData.Matching h n)
    (hT:0≤T) (hStar:0≤K.τStar) (hΦ:PhaseData h n Φ T) (hG:Data h hκ K n T G) :
    let μ:=canonicalTags h
    (∀j:Fin (n+1),Φ j 1 0=Φ j 0 0 ∧
      actualParameters q L (μ 1) j (Φ j 1) 0=actualParameters q L (μ 0) j (Φ j 0) 0) ∧
    coordinateMaximum q L κ K.Λ μ n Φ G 0=0 ∧ PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G 0=0 := by
  let μ:=canonicalTags h
  have hz:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have hrow (j:Fin (n+1)):Φ j 1 0=Φ j 0 0 ∧
      actualParameters q L (μ 1) j (Φ j 1) 0=actualParameters q L (μ 0) j (Φ j 0) 0:=by
    have ha:=BootstrapOriginalLowerData.axes_eq h3 hmatch (Nat.le_of_lt_succ j.isLt)
    have hθ:Φ j 1 0=Φ j 0 0:=by rw [(hΦ j 1).2.1,(hΦ j 0).2.1,ha]
    refine ⟨hθ,?_⟩
    rw [BootstrapCoarserParameterFlow.parameters_eq h h3 hz,BootstrapCoarserParameterFlow.parameters_eq h h3 hz]
    let p:=fun (z:FullChartSmooth.AxesOffset) (θ:ℝ)=>
      ((Intrinsic.A z.1.1 z.1.2,ActualSaddle.U z.1.1 z.1.2,ActualSaddle.V z.1.1 z.1.2),(θ,z.2))
    exact congrArg₂ p ha hθ
  have hc (j:ℕ) (hj:j≤n): (fun i=>center (μ 1 j i 0))=(fun i=>center (μ 0 j i 0)):=by
    have hcent (mode:Fin 2):(fun i=>center (μ mode j i 0))=h.initialCenters mode j:=by
      rw [←BootstrapInitialSections.centers_zero h mode j]
      funext i
      exact integral_congr_ae ((((on_unit h h3 mode).2.2 j i).2.2 0 hz).mono
        (fun x hx=>congrArg (fun z:ℝ=>z • x) hx))
    exact (hcent 1).trans ((hmatch j hj).trans (hcent 0).symm)
  have hcc (j:Fin n):HierarchyAlignedPositions.alignedCenterDifference L (fun b k i=>center (μ b k i 0)) n j=0:=by
    dsimp only [HierarchyAlignedPositions.alignedCenterDifference,HierarchyAlignedPositions.centerDifference,HierarchyAlignedPositions.center]
    rw [hc j j.isLt.le,hc n le_rfl]
    simp only [sub_self,smul_zero]
  have hd (j:Fin n) (i:Fin 4):wienerNorm (κ/2) 1 (coefficients (weight (κ/4) 1) (G j i 0 0-G j i 1 0))=0:=by
    have hs:(0:ℝ)≤min (T/tau q L j) K.τStar:=le_min (div_nonneg hT (tau_pos q L j).le) hStar
    have hh:=((hG.1.1.1 j i).2.2.2.1 0 ⟨le_rfl,hs⟩)
    exact le_antisymm (by simpa only [zero_div,mul_zero,sub_zero,intervalIntegral.integral_same] using hh)
      (RadialExteriorMonomialBounds.wienerNorm_nonneg ..)
  have hm:coordinateMaximum q L κ K.Λ μ n Φ G 0=0:=by
    have hpar (j:Fin n):actualParameters q L (μ 1) j (Φ j.castSucc 1) 0=
        actualParameters q L (μ 0) j (Φ j.castSucc 0) 0:=(hrow j.castSucc).2
    simp only [coordinateMaximum,zero_div,mul_zero,sub_zero,hcc,hpar,sub_self,norm_zero,Real.toNNReal_zero,hd]
    simp only [←bot_eq_zero,Finset.sup_bot,max_self]
    rfl
  refine ⟨hrow,hm,?_⟩
  have hp':actualParameters q L (μ 1) n (Φ (Fin.last n) 1) 0=
      actualParameters q L (μ 0) n (Φ (Fin.last n) 0) 0:=(hrow (Fin.last n)).2
  change PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G 0=0
  simp only [PresectionEntryDiscrepancy.size,hp',sub_self,smul_zero,norm_zero,hm,add_zero]

theorem initial {q L T κ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {K:Parameters} {hκ:0<κ}
    {G:Graphs n} {Φ:Phases n} {P ψ:ℝ} {w:VortexState} (h3:3≤q) (hp:Prepared h P w ψ)
    (hn:n<N) (hT:0≤T) (hStar:0≤K.τStar) (hΦ:PhaseData h n Φ T) (hG:Data h hκ K n T G) :
    let μ:=canonicalTags h
    (∀j:Fin (n+1),Φ j 1 0=Φ j 0 0 ∧
      actualParameters q L (μ 1) j (Φ j 1) 0=actualParameters q L (μ 0) j (Φ j 0) 0) ∧
    coordinateMaximum q L κ K.Λ μ n Φ G 0=0 ∧ PresectionEntryDiscrepancy.size q L κ K.Λ n μ Φ G 0=0 := by
  have hm:BootstrapOriginalLowerData.Matching h n:=fun j hj=>funext (prepared_lower_centers hp (hj.trans_lt hn))
  exact initial_of_matching h3 hm hT hStar hΦ hG

end EulerLean.Patch.BootstrapCoarserInitialDiscrepancy
