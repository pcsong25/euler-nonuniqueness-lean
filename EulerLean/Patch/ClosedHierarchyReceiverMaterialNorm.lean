import EulerLean.Patch.ClosedHierarchyMaterialNorm
import EulerLean.Patch.PhysicalHierarchySourceMaterialNormC1

/-!
# Every closed-time receiver for selected frozen material directions

The original larger history and GLOBAL BigMu(1+t) tags supply actual
coarse material norms first. The receiving union contains ALL FOUR
centroid balls, independently of the frozen set P and chosen i in P.
True spatial restriction precedes raw finiteness, toReal and the actual
closed-prefix image supremum. No numerical bound is used as a time
measurability or transport oracle.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ClosedHierarchyReceiverMaterialNorm
open Set Filter MeasureTheory Euler TransportMoment
open ClosedHierarchyMaterialNorm
open scoped ENNReal Topology

theorem receiver_bound {H q L δ c r : ℝ} (hH : 0 ≤ H) (hH1 : H ≤ 1) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 2*r < δ*Scales.R L n) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn 3 (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn 3 Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn 3 (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ k j y)
    (hmass : ∀ k ≤ N, ∀ j, (∫ y : Plane, μ₀ k j y)=1)
    (hCS : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) H, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (1+t) y=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, centroid (μ n i) (1+t) ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (P : Finset (Fin 4))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ j ∈ P.erase i,
      c*Scales.d q L n ≤ ‖centroid (μ n i) (1+t)-centroid (μ n j) (1+t)‖)
    (hpatch : ∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P, ∀ j ∈ Finset.univ\P,
      ∀ᵐ y ∂(volume : Measure Plane), μ n j (1+t) y ≠ 0 →
        c*Scales.d q L n ≤ ‖centroid (μ n i) (1+t)-y‖)
    (hsame : ∀ t ∈ Icc (0 : ℝ) H, ∀ k ∈ (Finset.range (N+1)).erase n, ∀ l : Fin 4,
      ∀ᵐ y ∂(volume : Measure Plane), μ k l (1+t) y ≠ 0 →
        ∀ j ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane),
          μ k j (1+t) z ≠ 0 → c*Scales.d q L k ≤ ‖y-z‖) :
    let ν := physicalTags μ
    let b := fun j => centroid (ν n j)
    let Q := SourceExteriorNormIdentification.neighborhood (2*r) b
    let F := fun i t => PhysicalHierarchyMaterialNorm.material q L N n ε ν (fun j => b j t) P i t
    let raw := fun t => P.sup (fun i : Fin 4 => eLpNorm (F i t) ⊤ (volume.restrict (Q t)))
    let B := fun t => (raw t).toReal
    let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
    (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P,
      (∀ j : Fin 4, ∀ x ∈ Metric.closedBall (b j t) (2*r),
        F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
          (fun k j => μ k j (1+t)) (fun j => b j t) P i x) ∧
      AEStronglyMeasurable (F i t) (volume.restrict (Q t)) ∧
      MemLp (F i t) ⊤ (volume.restrict (Q t)) ∧
      eLpNorm (F i t) ⊤ (volume.restrict (Q t)) ≤ ENNReal.ofReal M ∧
      eLpNorm (F i t) ⊤ (volume.restrict (Q t)) < ⊤ ∧
      (eLpNorm (F i t) ⊤ (volume.restrict (Q t))).toReal ≤ M) ∧
    (∀ t ∈ Icc (0 : ℝ) H, raw t ≤ ENNReal.ofReal M ∧ raw t < ⊤ ∧ 0 ≤ B t ∧ B t ≤ M) ∧
    BddAbove (B '' Icc (0 : ℝ) H) ∧ sSup (B '' Icc (0 : ℝ) H) ≤ M := by
  dsimp only
  let ν := physicalTags μ
  let b := fun j => centroid (ν n j)
  let S := fun t => Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let Q := SourceExteriorNormIdentification.neighborhood (2*r) b
  let F := fun i t => PhysicalHierarchyMaterialNorm.material q L N n ε ν (fun j => b j t) P i t
  let raw := fun t => P.sup (fun i : Fin 4 => eLpNorm (F i t) ⊤ (volume.restrict (Q t)))
  let B := fun t => (raw t).toReal
  let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
  have hData := ClosedHierarchyMaterialNorm.coarse_bound hH hH1 hq hL hScale hδ hδmax hc hc1 hnN ε hε
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ Z hcarrier hCenters P hpoint hpatch hsame
  have hM : 0 ≤ M := mul_nonneg (div_nonneg (by norm_num) hc.le)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hReceive (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (j : Fin 4) (x : Plane)
      (hx : x ∈ Metric.closedBall (b j t) (2*r)) : x ∈ S t := by
    have htri := dist_triangle x (b j t) (Z t+(Scales.R L n : Plane))
    have hcenter : dist (b j t) (Z t+(Scales.R L n : Plane)) ≤ δ*Scales.R L n := hCenters t ht j
    exact Metric.mem_ball.mpr (by
      linarith only [htri,Metric.mem_closedBall.mp hx,hcenter,hMargin])
  have hSubset (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : Q t ⊆ S t := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hReceive t ht j x (Metric.ball_subset_closedBall hj)
  have hRows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin 4) (hi : i ∈ P) :
      (∀ j : Fin 4, ∀ x ∈ Metric.closedBall (b j t) (2*r),
        F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
          (fun k j => μ k j (1+t)) (fun j => b j t) P i x) ∧
      AEStronglyMeasurable (F i t) (volume.restrict (Q t)) ∧
      MemLp (F i t) ⊤ (volume.restrict (Q t)) ∧
      eLpNorm (F i t) ⊤ (volume.restrict (Q t)) ≤ ENNReal.ofReal M ∧
      eLpNorm (F i t) ⊤ (volume.restrict (Q t)) < ⊤ ∧
      (eLpNorm (F i t) ⊤ (volume.restrict (Q t))).toReal ≤ M := by
    have hCoarse := hData.1 t ht i hi
    have hMeasure : volume.restrict (Q t) ≤ volume.restrict (S t) :=
      Measure.restrict_mono (hSubset t ht) le_rfl
    have hRaw := (eLpNorm_mono_measure (F i t) hMeasure).trans hCoarse.2.2.2.1
    exact ⟨fun j x hx => hCoarse.1 x (hReceive t ht j x hx),hCoarse.2.1.mono_measure hMeasure,
      hCoarse.2.2.1.mono_measure hMeasure,hRaw,hRaw.trans_lt ENNReal.ofReal_lt_top,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal hM)⟩
  have hRaw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : raw t ≤ ENNReal.ofReal M :=
    Finset.sup_le (fun i hi => (hRows t ht i hi).2.2.2.1)
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : B t ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRaw t ht)).trans_eq (ENNReal.toReal_ofReal hM)
  refine ⟨hRows,fun t ht => ⟨hRaw t ht,(hRaw t ht).trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_nonneg,hB t ht⟩,⟨M,?_⟩,?_⟩
  · rintro z ⟨t,ht,rfl⟩
    exact hB t ht
  · apply csSup_le ((show (Icc (0 : ℝ) H).Nonempty from ⟨0,⟨le_rfl,hH⟩⟩).image B)
    rintro z ⟨t,ht,rfl⟩
    exact hB t ht

/-- For P=univ ONLY, the actual full receiver-union norm is exactly the
existing literal physical source B. No restriction of receivers occurs. -/
theorem univ_eq_source_norm (q L : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (b : Fin 4 → ℝ → Plane) (r t : ℝ) :
    (Finset.univ.sup (fun i : Fin 4 => eLpNorm
      (PhysicalHierarchyMaterialNorm.material q L N n ε μ (fun j => b j t) Finset.univ i t) ⊤
      (volume.restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)))).toReal =
    SourceExteriorNormIdentification.materialNorm (2*r) (fun j => Scales.Gamma q L n*ε j) b
      (fun s => HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j s)) t := by
  simp only [SourceExteriorNormIdentification.materialNorm,PhysicalHierarchySourceMaterialNormC1.pointVelocity_eq]
  rfl

end EulerLean.Patch.ClosedHierarchyReceiverMaterialNorm
