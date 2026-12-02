import EulerLean.Patch.EndpointHierarchyMaterialBound
import EulerLean.Patch.PhysicalHierarchyMaterialNorm

/-!
# Actual closed-prefix material norms of globally shifted canonical tags

Physical tags are defined as BigMu(1+t) for ALL real t. Their SAME
canonical history is given on [0,3]; geometry is needed only on the
physical stopped prefix [0,H], H in [0,1]. Every physical query is a
genuine larger-history interior point, including both unit endpoints.
Original material identities precede spatial AE measurability, raw
L-infinity finiteness, real norms and the actual closed-time supremum.
No old middle representative is extrapolated outside its known slab.
Frozen indices and their maximum range over P; no self-patch gap is
required for an unobserved index outside P. All four centers remain.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ClosedHierarchyMaterialNorm
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open scoped ENNReal Topology

def physicalTags (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : ℕ → Fin 4 → ℝ → Plane → ℝ :=
  fun k j t => μ k j (1+t)

theorem coarse_bound {H q L δ c : ℝ} (hH : 0 ≤ H) (hH1 : H ≤ 1) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hc : 0 < c) (hc1 : c ≤ 1)
    {n N : ℕ} (hnN : n ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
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
    let S := fun t => Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
    let F := fun i t => PhysicalHierarchyMaterialNorm.material q L N n ε ν (fun j => b j t) P i t
    let raw := fun t => P.sup (fun i : Fin 4 => eLpNorm (F i t) ⊤ (volume.restrict (S t)))
    let B := fun t => (raw t).toReal
    let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
    (∀ t ∈ Icc (0 : ℝ) H, ∀ i ∈ P,
      (∀ x ∈ S t, F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
        (fun k j => μ k j (1+t)) (fun j => b j t) P i x) ∧
      AEStronglyMeasurable (F i t) (volume.restrict (S t)) ∧
      MemLp (F i t) ⊤ (volume.restrict (S t)) ∧
      eLpNorm (F i t) ⊤ (volume.restrict (S t)) ≤ ENNReal.ofReal M ∧
      eLpNorm (F i t) ⊤ (volume.restrict (S t)) < ⊤ ∧
      (eLpNorm (F i t) ⊤ (volume.restrict (S t))).toReal ≤ M) ∧
    (∀ t ∈ Icc (0 : ℝ) H, raw t ≤ ENNReal.ofReal M ∧ raw t < ⊤ ∧ 0 ≤ B t ∧ B t ≤ M) ∧
    BddAbove (B '' Icc (0 : ℝ) H) ∧ sSup (B '' Icc (0 : ℝ) H) ≤ M := by
  dsimp only
  let ν := physicalTags μ
  let b := fun j => centroid (ν n j)
  let S := fun t => Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let F := fun i t => PhysicalHierarchyMaterialNorm.material q L N n ε ν (fun j => b j t) P i t
  let raw := fun t => P.sup (fun i : Fin 4 => eLpNorm (F i t) ⊤ (volume.restrict (S t)))
  let B := fun t => (raw t).toReal
  let M := (131072/c)*Scales.h L^(2*Scales.beta q-1)
  have hM : 0 ≤ M := mul_nonneg (div_nonneg (by norm_num) hc.le)
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : 1+t ∈ Ioo (0 : ℝ) 3 := by
    constructor <;> linarith only [ht.1,ht.2,hH1]
  have hTranslate : PhysicalHierarchyGradientC1.gradient q L N n ε ν =
      fun p : ℝ × Plane => PhysicalHierarchyGradientC1.gradient q L N n ε μ ((1,(0 : Plane))+p) := by
    funext p
    simp only [PhysicalHierarchyGradientC1.gradient,ν,physicalTags,Prod.fst_add,Prod.snd_add,zero_add]
  have hActual (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin 4) (hi : i ∈ P) :
      ∀ x ∈ S t, F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
        (fun k j => μ k j (1+t)) (fun j => b j t) P i x ∧ ‖F i t x‖ ≤ M := by
    have hbi := Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_nonneg hδ.le (Scales.R_pos L n).le] :
        δ*Scales.R L n ≤ 2*δ*Scales.R L n) (hCenters t ht i)
    obtain ⟨_,_,_,hh⟩ := EndpointHierarchyMaterialBound.material_bound_at hq hL hScale hδ hδmax hc hc1
      (hTime t ht) hnN ε hε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
      (Z t) (hcarrier t ht) (hCenters t ht 0) (fun j => b j t) P i hbi (hpoint t ht i hi)
      (hpatch t ht i hi) (hsame t ht)
    intro x hx
    have hp := hh x (Metric.ball_subset_closedBall hx)
    let v := FrozenComponentVelocity.physical q L N n ε (fun k j => μ k j (1+t)) (fun j => b j t) P i
    have hF : F i t x = fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (1+t,x) (1,v) := by
      change fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε ν) (t,x) (1,v)=_
      rw [hTranslate,fderiv_comp_add_left]
      have he : ((1 : ℝ),(0 : Plane))+(t,x)=(1+t,x) := by
        apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,zero_add]
      rw [he]
    exact ⟨hF.trans hp.2.2.1,by rw [hF]; exact hp.2.2.2⟩
  have hCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j)
      (1+t) (Ioo_subset_Icc_self (hTime t ht))).1
  have hRows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin 4) (hi : i ∈ P) :
      (∀ x ∈ S t, F i t x=HierarchyMaterialFiniteRate.rate q L N n ε
        (fun k j => μ k j (1+t)) (fun j => b j t) P i x) ∧
      AEStronglyMeasurable (F i t) (volume.restrict (S t)) ∧
      MemLp (F i t) ⊤ (volume.restrict (S t)) ∧
      eLpNorm (F i t) ⊤ (volume.restrict (S t)) ≤ ENNReal.ofReal M ∧
      eLpNorm (F i t) ⊤ (volume.restrict (S t)) < ⊤ ∧
      (eLpNorm (F i t) ⊤ (volume.restrict (S t))).toReal ≤ M := by
    have hRate := HierarchyMaterialSpatialNorm.rate_aestronglyMeasurable (q := q) (n := n) hL hδ.le hδmax ε
      (fun k j => μ k j (1+t)) (fun j => b j t) P i (Z t)
      (fun k hk j => (hCurrent t ht k hk j).aestronglyMeasurable) (hcarrier t ht)
    have hEq := fun x hx => (hActual t ht i hi x hx).1
    have hASM : AEStronglyMeasurable (F i t) (volume.restrict (S t)) :=
      hRate.congr ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => (hEq x hx).symm))
    have hBound : ∀ᵐ x ∂(volume.restrict (S t)), ‖F i t x‖ ≤ M :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => (hActual t ht i hi x hx).2)
    have hRaw := eLpNormEssSup_le_of_ae_bound hBound
    rw [←eLpNorm_exponent_top] at hRaw
    have hFinite := hRaw.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hEq,hASM,memLp_top_of_bound hASM M hBound,hRaw,hFinite,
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

end EulerLean.Patch.ClosedHierarchyMaterialNorm
