import EulerLean.Patch.ClosedHierarchyMaterialSourceSum

/-! The four remote estimates of Lemma 4.2 on the same finite Euler histories.
The material variable in the physical clock cost is the closed-time supremum
of the actual derivative in the prescribed frozen velocities. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PreservedHierarchyExteriorCosts
open Set MeasureTheory Euler TransportMoment
open scoped ENNReal

/-- Every physical tag is exactly the supplied finite transport on the middle slab. -/
def Preserves (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ) (Ω₀ : Plane → ℝ)
    (R : ℝ) (X : ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane))
    (μ₀ : ℕ → Fin 4 → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  ∃ Ω Ωanchor F G μanchor,
    Flow.IsInvertibleRegularLagrangianFlowOn 3 (fun t => canonicalVelocity (Ω t)) F G ∧
    Flow.ExactTransportOn 3 Ω Ωanchor F ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Ω (1+t) = BoundedEulerTransport.vorticity Ω₀ R X t) ∧
    PreservedMiddleFiniteHierarchy.Properties q L N ε μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
      Ω Ωanchor F μ μanchor

/-- Both the extended-valued norm and its real finite value. -/
def NormBound (a : ℝ≥0∞) (C : ℝ) : Prop := a ≤ ENNReal.ofReal C ∧ a < ⊤ ∧ a.toReal ≤ C

private theorem normBound {a : ℝ≥0∞} {C : ℝ} (hc : 0 ≤ C) (ha : a ≤ ENNReal.ofReal C) :
    NormBound a C :=
  ⟨ha, ha.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq (ENNReal.toReal_ofReal hc)⟩

/-- The inner contribution in the sharp positive-index Hessian estimate (4.2). -/
def innerHessian (q L : ℝ) (n : ℕ) : ℝ :=
  Scales.R L n ^ (Scales.nu q - 3) * Scales.radialRatio L n ^ Scales.nu q

/-- The raw suprema and four physical-clock terms in (4.1)–(4.4). -/
def Bounds {ι : Type*} (q L H δ c : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    (ν : ι → ℕ → Fin 4 → ℝ → Plane → ℝ) (Z : ι → ℝ → Plane) : Prop :=
  let A := TransportedHierarchyClockCost.gradientRaw q L δ H N n ε ν Z
  let D := TransportedHierarchyClockCost.hessianRaw q L δ H N n ε ν Z
  let B := ClosedHierarchyMaterialSourceSum.materialRaw q L H δ N n ε ν Z
  let S := (8192/c) * HierarchyMaterialFiniteSumBound.sourceSum q L N n
  let g := Scales.h L ^ Scales.beta q
  NormBound A (64*g) ∧ NormBound D (256*g*Scales.R L n^(Scales.nu q-3)) ∧
  (∀ m : ℕ, n=m+1 → NormBound D (256*g*Scales.R L m^(Scales.nu q-3)) ∧
    D.toReal ≤ 256*g*(Scales.R L m^(Scales.nu q-3)+innerHessian q L n) ∧
    256*g*(Scales.R L m^(Scales.nu q-3)+innerHessian q L n) ≤ 512*g*Scales.R L m^(Scales.nu q-3)) ∧
  NormBound B S ∧ S ≤ (131072/c)*Scales.h L^(2*Scales.beta q-1) ∧
  (∀ κ t, t ∈ Icc (0 : ℝ) H → ∀ P ∈ TransportedHierarchyClockCost.sourcePointSets, ∀ i ∈ P,
    let b := fun j => centroid (ν κ n j) t
    let V := PhysicalHierarchyMaterialNorm.material q L N n ε (ν κ) b P i t
    let U := Metric.ball (Z κ t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
    MemLp V ⊤ (volume.restrict U) ∧ ∀ x ∈ U,
      V x=HierarchyMaterialFiniteRate.rate q L N n ε (fun k j => ν κ k j t) b P i x) ∧
  IntervalIntegrable (fun _ : ℝ => Scales.ExteriorClockCosts.physicalCost q L n A.toReal B.toReal D.toReal) volume 0 H ∧
  (∫ _t in (0 : ℝ)..H, Scales.ExteriorClockCosts.physicalCost q L n A.toReal B.toReal D.toReal) ≤
    (65856+131072/c)*g

/-- A single selection of extended histories works for every stopped prefix and every index. -/
theorem exists_extensions {ι : Type*} (q L : ℝ) (N : ℕ) (ε : Fin 4 → ℝ)
    (hε : ∀ j, |ε j| = 1) (Ω₀ : ι → Plane → ℝ) (μ₀ : ι → ℕ → Fin 4 → Plane → ℝ)
    (hΩ₁ : ∀ κ, MemLp (Ω₀ κ) 1 volume) (hΩTop : ∀ κ, MemLp (Ω₀ κ) ⊤ volume)
    {R : ι → ℝ} (hs : ∀ κ x, x ∉ Metric.closedBall (0 : Plane) (R κ) → Ω₀ κ x = 0)
    {X : (κ : ι) → ℕ → ℝ → C(CompactLabelTransport.Labels (R κ), Plane)}
    (hX : ∀ κ m, RegularizedEuler.Conclusion (Ω₀ κ) (hΩ₁ κ) m (R κ) (X κ m))
    (hPartition : ∀ κ, Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε (μ₀ κ))
    (h1 : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) 1 volume)
    (hTop : ∀ κ k, k ≤ N → ∀ j, MemLp (μ₀ κ k j) ⊤ volume)
    (hcs : ∀ κ k, k ≤ N → ∀ j, HasCompactSupport (μ₀ κ k j))
    (hpos : ∀ κ k, k ≤ N → ∀ j, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ κ k j y)
    (hmass : ∀ κ k, k ≤ N → ∀ j, (∫ y, μ₀ κ k j y) = 1) :
    ∃ μ : ι → ℕ → Fin 4 → ℝ → Plane → ℝ,
      (∀ κ, Preserves q L N ε (Ω₀ κ) (R κ) (X κ) (μ₀ κ) (μ κ)) ∧
      ∀ (H δ c : ℝ) (n : ℕ) (Z : ι → ℝ → Plane), 0 ≤ H → H ≤ 1 → 3 ≤ q →
        Real.log 8 ≤ L → Real.log 2 ≤ 3*Scales.alpha q*L → 0 < δ → δ ≤ 1/64 →
        0 < c → c ≤ 1 → n ≤ N →
        let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
        (∀ κ, ClosedHierarchyMaterialSourceSum.Geometry q L H δ c N n (ν κ) (Z κ)) →
        Bounds q L H δ c N n ε ν Z := by
  obtain ⟨μ, hpres, hmat⟩ := ClosedHierarchyMaterialSourceSum.exists_extensions q L N ε hε Ω₀ μ₀
    hΩ₁ hΩTop hs hX hPartition h1 hTop hcs hpos hmass
  refine ⟨μ, hpres, ?_⟩
  intro H δ c n Z hH hH1 hq hL hScale hδ hδmax hc hc1 hn
  dsimp only
  let ν := fun κ => ClosedHierarchyMaterialNorm.physicalTags (μ κ)
  intro hg
  obtain ⟨hpoint, hB, hBfin, hBreal, hS⟩ := hmat H δ c n Z hH hH1 hq hL hScale hδ hδmax hc hc1 hn hg
  have hcurrent (κ : ι) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : ∀ k ≤ N, ∀ j,
      MemLp (ν κ k j t) 1 volume ∧ MemLp (ν κ k j t) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ν κ k j t y) ∧ (∫ y, ν κ k j t y)=1 := by
    obtain ⟨Ω, Ωanchor, F, G, μanchor, _, _, _, hprops⟩ := hpres κ
    exact hprops.2.2.2.1 (1+t) ⟨by linarith only [ht.1], by linarith only [ht.2,hH1]⟩
  let A := TransportedHierarchyClockCost.gradientRaw q L δ H N n ε ν Z
  let D := TransportedHierarchyClockCost.hessianRaw q L δ H N n ε ν Z
  let g := Scales.h L ^ Scales.beta q
  have hg0 : 0 ≤ g := (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hA : NormBound A (64*g) := by
    apply normBound (mul_nonneg (by norm_num) hg0)
    refine iSup_le fun κ => iSup_le fun t => iSup_le fun ht => ?_
    have hp := hcurrent κ t ht
    exact (HierarchyExteriorSpatialRegularity.gradient_essential_norm_bound hq hL hScale hδ.le hδmax hn ε hε
      (fun k j => ν κ k j t) (Z κ t) (fun k hk j => memLp_one_iff_integrable.mp (hp k hk j).1)
      (fun k hk j => (hp k hk j).2.2.1) (fun k hk j => (hp k hk j).2.2.2) ((hg κ).carrier t ht)).2.1
  have hD : NormBound D (256*g*Scales.R L n^(Scales.nu q-3)) := by
    apply normBound (mul_nonneg (mul_nonneg (by norm_num) hg0) (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
    refine iSup_le fun κ => iSup_le fun t => iSup_le fun ht => ?_
    have hp := hcurrent κ t ht
    exact (HierarchyExteriorCoarseHessian.hessian_essential_norm_bound hq hL hδ.le hδmax hn ε hε
      (fun k j => ν κ k j t) (Z κ t) (fun k hk j => memLp_one_iff_integrable.mp (hp k hk j).1)
      (fun k hk j => (hp k hk j).2.2.1) (fun k hk j => (hp k hk j).2.2.2) ((hg κ).carrier t ht)).2.1
  have hCost := Scales.ExteriorClockCosts.constant_integrated_cost_bound (CA:=64) (CB:=131072/c) (CH:=256)
    hq (Scales.L_pos_of_log_eight_le hL).le n (a:=0) (b:=H) hH (by linarith only [hH1])
    (by norm_num) (div_nonneg (by norm_num) hc.le) (by norm_num) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hA.2.2 (hBreal.trans hS) (by simpa only [mul_assoc] using hD.2.2)
  have hConst : (64:ℝ)+131072/c+256+256^2 = 65856+131072/c := by ring
  rw [hConst] at hCost
  refine ⟨hA, hD, ?_, ⟨hB,hBfin,hBreal⟩, hS, hpoint, hCost⟩
  intro m he
  subst n
  let O := Scales.R L m^(Scales.nu q-3)
  let I := innerHessian q L (m+1)
  have hO : 0 ≤ O := (Real.rpow_pos_of_pos (Scales.R_pos L m) _).le
  have hI : 0 ≤ I := mul_nonneg (Real.rpow_pos_of_pos (Scales.R_pos L (m+1)) _).le
    (Real.rpow_pos_of_pos (Scales.radialRatio_pos L (m+1)) _).le
  have hIO : I ≤ O := Scales.ExteriorHierarchySums.sharp_inner_le_outer hq (Scales.L_pos_of_log_eight_le hL).le m
  have hsD : NormBound D (256*g*O) := by
    apply normBound (mul_nonneg (mul_nonneg (by norm_num) hg0) hO)
    refine iSup_le fun κ => iSup_le fun t => iSup_le fun ht => ?_
    have hp := hcurrent κ t ht
    exact (HierarchyExteriorSpatialRegularity.hessian_essential_norm_bound hq hL hδ.le hδmax hn ε hε
      (fun k j => ν κ k j t) (Z κ t) (fun k hk j => memLp_one_iff_integrable.mp (hp k hk j).1)
      (fun k hk j => (hp k hk j).2.2.1) (fun k hk j => (hp k hk j).2.2.2) ((hg κ).carrier t ht)).2.1
  refine ⟨hsD, hsD.2.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI)
    (mul_nonneg (by norm_num) hg0)), ?_⟩
  calc
    256*g*(O+I) ≤ 256*g*(O+O) := mul_le_mul_of_nonneg_left (add_le_add_right hIO O) (mul_nonneg (by norm_num) hg0)
    _ = 512*g*O := by ring

end EulerLean.Patch.PreservedHierarchyExteriorCosts
