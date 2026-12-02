import EulerLean.Patch.MaterialLineQuadrupole
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Patch.HierarchyRecenteredExteriorBallC1

/-! The original balanced disks and the actual stopped carriers determine the
moving line used by the signed receiver quadrupole on printed page 56. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialAdjacentLineFromTags
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales TransportMoment
open SelectedCurrentAdjacentLineHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- Recover both the preliminary interval and the receiver interval directly
from the four transported disks in each of the two adjacent configurations. -/
theorem on_history {q L B δ ap T tin S : ℝ} {k N : ℕ} {hq₀ : 1 < q}
    (hk : k+1 ≤ N) (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hap : 0 < ap) (hMargin : h L/4 ≤ δ) (htin : 0 ≤ tin) (hS : 0 ≤ S) (hEnd : tin+tau q L k*S ≤ T)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) :
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) →
    ∀ radius : ℕ → ℝ, (∀ j ∈ Icc k (k+1), ap ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i l : Fin 4, i ≠ l →
      radius j*d q L j ≤ ‖CorrectedEnergyStatic.center (μ j i t)-CorrectedEnergyStatic.center (μ j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (CorrectedEnergyStatic.center (μ j i t)) (radius j*d q L j/32) → μ j i t x=0) →
    CurrentAdjacentData q L δ ap T tin S k N Ω μ := by
  classical
  dsimp only
  intro hMacro radius hRadius hSep hCore
  let Ω := (e ψ).vorticity
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
  let Z := TransportedCanonicalReference.reference 1 Ω
  obtain ⟨hf,hΩ,h1,hTop,hPart,hTr,hProp,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hf hΩ h1 hTop
  have hMacro1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (Z t+(R L j:Plane)) (δ*R L j) → μ j i t x=0 := by
    dsimp only [Z,Ω]
    rw [←hRef t ht]
    exact hMacro t ht j hj i
  let v₀ := fun (j : ℕ) (i : Fin 4) => if hj : j≤N then
    if j=N then rotation (Circle.exp ψ) (centralState v.1 v.2 i)
    else CenteredGeometry.configuration 1 (p.val ⟨j,Nat.lt_succ_of_le hj⟩) 0 0 0 i else 0
  have hBalanced (j : ℕ) (hj : j ∈ Icc k (k+1)) : (∑ i : Fin 4, v₀ j i)=0 := by
    have hjN := hj.2.trans hk
    by_cases hjTop : j=N
    · simp only [v₀,dif_pos hjN,if_pos hjTop,Fin.sum_univ_four,centralState_zero,centralState_one,
        centralState_two,centralState_three,map_neg,add_neg_cancel,zero_add]
    · simpa only [v₀,dif_pos hjN,if_neg hjTop,CenteredGeometry.configuration] using
        CenteredGeometry.points_sum (0:Plane)
          (Reconstruction.fromSaddle 1 (p.val ⟨j,Nat.lt_succ_of_le hjN⟩) 0 0).1
          (Reconstruction.fromSaddle 1 (p.val ⟨j,Nat.lt_succ_of_le hjN⟩) 0 0).2
  have hDisk (j : ℕ) (hj : j ∈ Icc k (k+1)) (i : Fin 4) :
      μ₀ j i=ᵐ[volume] InitialClusterEnergy.translatedDensity (a q L j) ((R L j:Plane)+d q L j • v₀ j i) := by
    have hjN := hj.2.trans hk
    apply Eventually.of_forall
    intro x
    simp only [μ₀,TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hjN,TriggeredHierarchyInitialData.initialTag,
      QuietHierarchyEulerParameterFamily.radii,TranslatedDiskLp.density,InitialClusterEnergy.translatedDensity,
      TriggeredHierarchyInitialData.centers,QuietHierarchyEulerParameterFamily.centers,v₀,sub_eq_add_neg]
    split <;> rename_i hCase
    · rw [show j=N from hCase]
    · rfl
  have hRaw := HierarchyAdjacentMeanNormalizedLineC1.bound hT hT1 hq hL hScale hδ.le hδmax (half_pos hap)
    hMargin hk strength (fun i => by fin_cases i <;> norm_num [strength]) hf hΩ h1 hTop μ μ₀
    (fun j _ i => hTr j i) (Eventually.of_forall (fun x => congrFun hPart x))
    (fun j hj i => (hProp j hj i).1) (fun j hj i => (hProp j hj i).2.1)
    (fun j hj i => (hProp j hj i).2.2.1) (fun j hj i => (hProp j hj i).2.2.2.1)
    (fun j hj i => (hProp j hj i).2.2.2.2.1) (fun j hj i => (hProp j hj i).2.2.2.2.2)
    hMacro1 (fun _ => radius) (fun _ _ j hj => ⟨(half_le_self hap.le).trans (hRadius j hj).1,(hRadius j hj).2⟩)
    (fun t ht j hj i l hl => hSep t ht j hj i l (Finset.ne_of_mem_erase hl).symm) hCore
    v₀ hBalanced hDisk tin S htin hS hEnd
  let c := fun j => SourceMeanCenter.mean (fun i : Fin 4 => TransportMoment.centroid (μ j i))
  have hMean (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ N) :
      ‖c j t-(Z t+(R L j:Plane))‖ ≤ δ*R L j := by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (HierarchyRecenteredExteriorBallC1.mean_mem_closedBall
      (b:=fun i => TransportMoment.centroid (μ j i)) (fun i => (hRaw.1.1 t ht j hj i).2.2.2.2.2.1))
  refine ⟨hRaw.2.2,hRaw.1.1,hMean,?_⟩
  intro s hs
  let gap := R L k-R L (k+1)
  let τ := tau q L k
  let t := tin+τ*s
  let g := c k t-c (k+1) t
  let z := gap⁻¹ • g
  have hGap : 0 < gap := hRaw.2.2.1
  have hτ : 0 < τ := tau_pos _ _ _
  have ht : t ∈ Icc (0:ℝ) T := by
    have hStart : tin+τ*(-(tin/τ))=0 := by rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
    exact ⟨hStart.symm.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hs.1 hτ.le) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hτ.le) _).trans hEnd⟩
  have hg : ‖g-(gap:Plane)‖ ≤ δ*R L k+δ*R L (k+1) := by
    have he : g-(gap:Plane)=(c k t-(Z t+(R L k:Plane)))-(c (k+1) t-(Z t+(R L (k+1):Plane))) := by
      dsimp only [g,gap]; push_cast; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hMean t ht k ((Nat.le_succ _).trans hk)) (hMean t ht (k+1) hk))
  have hR := StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self k)
  have he1 : gap⁻¹ • (gap:Plane)=(1:Plane) := by simp [Complex.real_smul,hGap.ne']
  have hClose : ‖z-1‖ ≤ 3*δ := by
    rw [show z-1=gap⁻¹ • (g-(gap:Plane)) by rw [smul_sub,he1],norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hGap.le)]
    calc
      _ ≤ gap⁻¹*(δ*R L k+δ*R L (k+1)) := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hGap.le)
      _ = (δ*(R L k+R L (k+1)))/gap := by ring
      _ ≤ 3*δ := (div_le_iff₀ hGap).mpr (by
        have hsum : R L k+R L (k+1) ≤ 3*gap := by dsimp only [gap]; linarith only [hR,(R_pos L k).le]
        exact (mul_le_mul_of_nonneg_left hsum hδ.le).trans_eq (by ring))
  refine ⟨hClose,?_⟩
  have hh := norm_sub_norm_le (1:Plane) z
  rw [norm_one,norm_sub_rev] at hh
  change 1/2 ≤ ‖z‖
  linarith only [hClose,hδmax,hh]

/-- The complete tensor motion on the prepared or measured original
history costs a fixed multiple of (1+s₀)(τₖh^β+Dₖ⁻¹) in the receiver weight. -/
theorem weighted_on_history {lam : ℝ} (hlam : 0 < lam) :
    ∃ W > 0, ∀ {q L B δ ap T tin S K a₀ C₀ : ℝ} {k N : ℕ} {hq₀ : 1 < q},
    k+1 ≤ N → 0 < T → T ≤ 1 → 3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L →
    0 < δ → δ ≤ 1/64 → 0 < ap → h L/4 ≤ δ → 0 ≤ tin → 0 ≤ S → tin+tau q L k*S ≤ T →
    ∀ (p : Parameters q L B N) (u : ℝ → VortexState), a₀ < 0 → 0 ≤ C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ ψ : ℝ,
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t x=0) →
    ∀ radius : ℕ → ℝ, (∀ j ∈ Icc k (k+1), ap ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i l : Fin 4, i ≠ l →
      radius j*d q L j ≤ ‖CorrectedEnergyStatic.center (μ j i t)-CorrectedEnergyStatic.center (μ j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc k (k+1), ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (CorrectedEnergyStatic.center (μ j i t)) (radius j*d q L j/32) → μ j i t x=0) →
    ∀ (θ : ℝ) (b : ℝ → ℝ), IntegrableOn b (Icc 0 S) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ b s) →
    let g := MaterialLineQuadrupole.freezingError q L tin k μ u θ
    let w := CurrentWeightedDifferenceIntegral.weight b
    let C := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    ContinuousOn g (Icc (0:ℝ) S) ∧ IntegrableOn (fun s => w s*g s) (Icc 0 S) ∧
      (∫ s in 0..S, w s*g s) ≤ W*C*(C₀+4)*(1+tin/tau q L k)*(tau q L k*h L^beta q+(D q L k)⁻¹) := by
  obtain ⟨W,hW,hCost⟩ := MaterialLineQuadrupole.weighted hlam
  refine ⟨W,hW,?_⟩
  intro q L B δ ap T tin S K a₀ C₀ k N hq₀ hk hT hT1 hq hL hScale hδ hδmax hap hMargin htin hS hEnd
    p u ha hC₀ hSource e he ψ
  dsimp only
  intro hMacro radius hRadius hSep hCore θ b hb hLower
  have hLine := on_history hk hT hT1 hq hL hScale hδ hδmax hap hMargin htin hS hEnd p (u 0) he ψ
    hMacro radius hRadius hSep hCore
  obtain ⟨hC,_,hI,hBound⟩ := hCost hq hL hap hδmax htin hS ha hC₀ hSource hLine θ b hb hLower
  refine ⟨hC,hI,hBound.trans ?_⟩
  have hRatio : positionRatio q L k ≤ (D q L k)⁻¹ := by
    rw [D,inv_div,positionRatio]
    apply div_le_div_of_nonneg_left (d_pos q L k).le hLine.1.1
    exact sub_le_self _ (R_pos L _).le
  have hτ := tau_pos q L k
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hRatio) (by positivity)

end EulerLean.Patch.MaterialAdjacentLineFromTags
