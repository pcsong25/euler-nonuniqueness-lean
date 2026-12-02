import EulerLean.Patch.BootstrapPositiveSection
import EulerLean.Vortex.SourceEntryMatching

/-! All four normalized physical centroids at the first positive crossing,
using the very rotation matched by Definition 4.1 (PDF pp. 59–60). -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCrossingState
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open HierarchySourceCurrentWeightedDefectC1 BootstrapPositiveSection

theorem centered_points {q L t : ℝ} {N : ℕ} {hq : 1 < q} (h : Pair q L N hq)
    (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    centered h mode n t = FullChartSmooth.pointsCLM (axes q L n (tags h mode) t) := by
  let b := centers h mode n t
  let y : Configuration := fun i => CorrectedEnergyStatic.center
    (CanonicalSpatialRescaling.density (d q L n) 1 (tags h mode n i t))
  have hy (i : Fin 4) : y i = (d q L n)⁻¹ • b i :=
    BootstrapFiniteSections.normalized_center h h3 mode n i ht
  have hc : centroid (y 0) (y 1) (y 2) (y 3) =
      (d q L n)⁻¹ • centroid (b 0) (b 1) (b 2) (b 3) := by
    simp only [centroid,hy,Complex.real_smul,div_eq_mul_inv]
    ring
  funext i
  have hi := congrFun (OffsetErrors.configuration_reconstruction y) i
  change centroid (y 0) (y 1) (y 2) (y 3) +
    FullChartSmooth.pointsCLM (axes q L n (tags h mode) t) i = y i at hi
  change (d q L n)⁻¹ • (b i - centroid (b 0) (b 1) (b 2) (b 3)) = _
  rw [hy i,hc] at hi
  rw [smul_sub]
  exact (eq_sub_of_add_eq' hi).symm

theorem entry_chart {q L H ts : ℝ} {N n : ℕ} {hq : 1 < q} {C : Constants}
    {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq}
    (hU : 2*C.hStar ≤ 1/16) (hδ : C.δstar ≤ 1/16) (hg : Regime C B r h H) (hn : n < N)
    (hit : positive q L N n H C.hStar C.Rout (tags h) = some ts) (turn : ℕ → Circle)
    (hmatch : Matched C r h H turn) :
    let μ := tags h 1
    let A := action q L n μ ts
    let U := unstable q L n μ ts
    let V := stable q L n μ ts
    let ξ := offset q L n μ ts
    (A,U,V) ∈ smallSaddleBox ∧ ‖ξ‖ ≤ 1/16 ∧
      ∃ θ : ℝ, turn n = Circle.exp θ ∧ centered h 1 n ts = CenteredGeometry.configuration A U V θ ξ := by
  obtain ⟨_,ht,_,hs,_,_,_⟩ := donor hg hn hit
  have hts : ts ∈ Icc (0:ℝ) H := ⟨ht.1.trans hs.1,hs.2⟩
  obtain ⟨h3,_,_,_,geom,_⟩ := hg
  let γ := axes q L n (tags h 1) ts
  let A := Intrinsic.A γ.1.1 γ.1.2
  let U := ActualSaddle.U γ.1.1 γ.1.2
  let V := ActualSaddle.V γ.1.1 γ.1.2
  obtain ⟨_,huobs,hvobs,hu,hv,ha,hξ⟩ :=
    ((geom.2.2 1 n hn.le ts hts).2.2.2.2.1 (chart_before hn hit le_rfl)).1
  have hbox : (A,U,V) ∈ smallSaddleBox := by
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp (ha.trans hδ)
    exact ⟨⟨by dsimp only [A,γ]; linarith,by dsimp only [A,γ]; linarith⟩,
      by simpa only [mem_Icc,neg_div] using abs_le.mp (hu.trans hU),
      by simpa only [mem_Icc,neg_div] using abs_le.mp (hv.trans hδ)⟩
  obtain ⟨θ,hθ,hrot⟩ := hmatch.2.1 n hn ts hit
  have htuple : γ = FullChartSmooth.inverseTuple ((A,U,V),(θ,γ.2)) := Prod.ext hθ rfl
  have hcenter : centered h 1 n ts = CenteredGeometry.configuration A U V θ γ.2 := by
    rw [centered_points h h3 1 n ⟨hts.1,hts.2.trans geom.1.2⟩]
    exact congrArg FullChartSmooth.pointsCLM htuple
  dsimp only
  rw [huobs,hvobs]
  exact ⟨hbox,hξ.trans hδ,θ,hrot,hcenter⟩

/-- The Lipschitz constant is fixed before all scales, histories, levels and sections. -/
theorem exists_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ {q L H ts : ℝ} {N n : ℕ} {hq : 1 < q} {C : Constants}
      {B : BootstrapRegimeComparison.Constants} {r : Reference} {h : Pair q L N hq},
      2*C.hStar ≤ 1/16 → C.δstar ≤ 1/16 → Regime C B r h H → n < N →
      positive q L N n H C.hStar C.Rout (tags h) = some ts →
      ∀ turn : ℕ → Circle, Matched C r h H turn →
        ‖centered h 1 n ts - RotationNormalization.rotateConfiguration (turn n) (r.config 0)‖ ≤
          M * error q L C n ts := by
  obtain ⟨M,hM,hbound⟩ := SourceEntryMatching.exists_matched_distance_bound
  refine ⟨M,hM,?_⟩
  intro q L H ts N n hq C B r h hU hδ hg hn hit turn hmatch
  obtain ⟨_,ht,_,hs,_,_,_⟩ := donor hg hn hit
  have hts : ts ∈ Icc (0:ℝ) H := ⟨ht.1.trans hs.1,hs.2⟩
  have hcoord := pointwise hg hn hit ⟨hts.1,le_rfl⟩
  have hcross := exit_unstable hg hn hit
  obtain ⟨hbox,hξ,θ,hrot,hcenter⟩ := entry_chart hU hδ hg hn hit turn hmatch
  have hvalid := hg.2.1
  have hstar := hvalid.1.2.2.1
  have hm := hbound _ _ _ C.hStar θ 0 _ hbox
    (by rw [abs_of_pos hstar]; linarith only [hU,hstar]) hξ r.orbit hvalid.2.2.2.2.2.2.1.1
  rw [hcenter,hrot]
  simp only [sub_zero] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (max_le (max_le hcoord.1 (max_le hcross hcoord.2.1)) hcoord.2.2.1) hM.le)

end EulerLean.Patch.BootstrapCrossingState
