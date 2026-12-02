import EulerLean.Patch.NonselfActualCentroidMaterialBound

/-!
# Actual-centroid material integrals on the closed quarter ball

Source PDF p.32, the spatial material-integral estimate needed for the
larger concentric receiving neighborhood in (4.5). At each fixed receiver
x the nonself velocity V(x) is frozen as a SPACE-CONSTANT direction.
Replacing only the observed center by x in the proved frozen-direction
estimate retains all actual source densities, signs and companions.
The actual centroid direction differs from V(x) by its proved mean
correction and a genuine spatial gradient mean-value estimate.

All signed material rows are integrable before the neighborhood affine
identity and actual iterated differentiation. This is a spatial consumer:
no material time jet, joint time infinity or full stopped-regime producer
is assumed or asserted. Existing smaller-ball modules stay unchanged.
-/

noncomputable section
namespace EulerLean.Patch.NonselfMaterialWideBall
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem point_direction_bound {q L δ cstar : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hc : 0 < cstar) (hc1 : cstar ≤ 1) (hMargin : Scales.h L*cstar/4 ≤ δ)
    {k N : ℕ} (hkN : k ≤ N) (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1)
    (μ : ℕ → Fin 4 → Plane → ℝ) (b : ℕ → Fin 4 → Plane) (i : Fin 4) (Z x : Plane)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ j l y)=1)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l y=0)
    (hbi : b k i ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      cstar*Scales.d q L j ≤ ‖b j l-b j v‖)
    (hLocal : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (b j l) (cstar*Scales.d q L j/32) → μ j l y=0)
    (hx : x ∈ Metric.closedBall (b k i) (cstar*Scales.d q L k/4)) (m : ℕ) :
    let s := NonselfMaterialCentroidIndexing.indices N k i
    let a := fun p : ℕ × Fin 4 => Scales.Gamma q L p.1*ε p.2
    let ρ := fun p : ℕ × Fin 4 => μ p.1 p.2
    let V := HierarchyVelocitySplitting.nonself q L N k i ε μ
    let F := NonselfMaterialCentroidAlgebra.field s a ρ (V x)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))
    (∀ p ∈ s, Integrable (ExteriorMaterialRate.materialDensity
      (fun y => a p*ρ p y) x (V x)
      (canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ))) volume) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) F x ∧
      ‖iteratedFDeriv ℝ m F x‖ ≤
        (33554432/cstar^4)*(16/cstar)^m*(m.factorial : ℝ)/
          ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
  let b' := Function.update (b k) i x
  have hd := Scales.d_pos q L k
  have hcd : 0 < cstar*Scales.d q L k := mul_pos hc hd
  have hRadius := NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hBall : Metric.closedBall (b k i) (cstar*Scales.d q L k/4) ⊆
      Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall' (by
      have hh := Metric.mem_closedBall.mp hbi
      linarith only [hh,hRadius])
  have hGap (j : ℕ) (hj : j ≤ N) (l : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), μ j l y ≠ 0 →
        ∀ v ∈ Finset.univ.erase l, ∀ᵐ z ∂(volume : Measure Plane), μ j v z ≠ 0 →
          (cstar/2)*Scales.d q L j ≤ ‖y-z‖ := by
    filter_upwards [hLocal j hj l] with y hy hny v hv
    have hyin : y ∈ Metric.closedBall (b j l) (cstar*Scales.d q L j/32) := by
      by_contra hh
      exact hny (hy hh)
    filter_upwards [hLocal j hj v] with z hz hnz
    have hzin : z ∈ Metric.closedBall (b j v) (cstar*Scales.d q L j/32) := by
      by_contra hh
      exact hnz (hz hh)
    have hy' : ‖b j l-y‖ ≤ cstar*Scales.d q L j/32 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hyin
    have hz' : ‖z-b j v‖ ≤ cstar*Scales.d q L j/32 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hzin
    have ht := (norm_sub_le_norm_sub_add_norm_sub (b j l) y (b j v)).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub y z (b j v)))
    have hjcd := mul_pos hc (Scales.d_pos q L j)
    linarith [hsep j hj l v hv]
  have hPatch := NonselfCentroidBallSpatial.active_gap hc hd (b k) (μ k) i
    (hsep k hkN i) (fun j _ => hLocal k hkN j) hx
  have hOld := NonselfMaterialAllDerivatives.all_orders hq hL hScale hδ hδmax
    (half_pos hc) (by linarith only [hc1] : cstar/2 ≤ 1) hkN ε hε μ b' i Z x
    h1 hTop hpos hmass hcarrier (by simpa only [b',Function.update_self] using hBall hx)
    (hBall hx) (by simp only [b',Function.update_self,sub_self,norm_zero]; positivity)
    (by simpa only [b',Function.update_self] using hPatch) hGap m
  have hVe : FrozenComponentVelocity.physical q L N k ε μ b' {i} i =
      HierarchyVelocitySplitting.nonself q L N k i ε μ x := by
    rw [HierarchyMaterialRemoteAllDerivatives.frozen_singleton_eq_nonself]
    simp only [b',Function.update_self]
  have hEq := NonselfMaterialCentroidIndexing.frozen_field_eq q L hkN ε μ b' i
  rw [hVe] at hEq
  have hBase : (2097152/(cstar/2)^4)*(8/(cstar/2))^m =
      (33554432/cstar^4)*(16/cstar)^m := by
    congr 1
    · field_simp
      ring
    · congr 1
      field_simp
      ring
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hmem := NonselfMaterialCentroidIndexing.mem_indices.mp hp
    simpa only [hVe] using hOld.1 p.1 hmem.1 p.2 hmem.2
  · rw [hEq]
    exact hOld.2.1
  · rw [hEq]
    simpa only [hBase] using hOld.2.2.2

theorem all_orders {T q L δ cstar : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cstar) (hc1 : cstar ≤ 1)
    (hMargin : Scales.h L*cstar/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hsupp : HasCompactSupport (μ₀ k i))
    (hμ : AEStronglyMeasurable (Function.uncurry (μ k i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z+(Scales.R L j : Plane)) (δ*Scales.R L j) → μ j l t y=0)
    (hbi : centroid (μ k i) t ∈ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      cstar*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hLocal : ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (cstar*Scales.d q L j/32) → μ j l t y=0)
    (x : Plane) (hx : x ∈ Metric.closedBall (centroid (μ k i) t) (cstar*Scales.d q L k/4))
    (m : ℕ) :
    (∀ p ∈ NonselfMaterialCentroidIndexing.indices N k i,
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L p.1*ε p.2)*μ p.1 p.2 t y) x
        (deriv (centroid (μ k i)) t) (canonicalVelocity (Ω t))) volume) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x ∧
      ‖iteratedFDeriv ℝ m (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x‖ ≤
        ((33554432/cstar^4)+(1179648/cstar^4)*(16/cstar)^2)*
          (16/cstar)^m*((m+2).factorial : ℝ)/
            ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
  let ν := fun j l => μ j l t
  let b : Fin 4 → Plane := fun l => centroid (μ k l) t
  let s := NonselfMaterialCentroidIndexing.indices N k i
  let a := fun p : ℕ × Fin 4 => Scales.Gamma q L p.1*ε p.2
  let ρ := fun p : ℕ × Fin 4 => ν p.1 p.2
  let u := canonicalVelocity (Ω t)
  let V := HierarchyVelocitySplitting.nonself q L N k i ε ν
  let v := deriv (centroid (μ k i)) t
  let w := V x
  let F := NonselfMaterialCentroidAlgebra.field s a ρ v u
  let F₀ := NonselfMaterialCentroidAlgebra.field s a ρ w u
  have htC : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  have hcur1 (j : ℕ) (hj : j ≤ N) (l : Fin 4) : MemLp (ν j l) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (h1 j hj l) t htC).1
  have hcurTop (j : ℕ) (hj : j ≤ N) (l : Fin 4) : MemLp (ν j l) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj l) (hTop j hj l) t htC).1
  have hProb (j : ℕ) (hj : j ≤ N) (l : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr j hj l t htC) (memLp_one_iff_integrable.mp (h1 j hj l)) (hpos j hj l)
  have hMass (j : ℕ) (hj : j ≤ N) (l : Fin 4) : (∫ y : Plane, ν j l y)=1 :=
    (hProb j hj l).2.2.trans (hmass j hj l)
  have hU : u=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε ν) := by
    funext y
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t htC y).2.2.2.1
  have hI (p : ℕ × Fin 4) (hp : p ∈ s) : Integrable (ρ p) volume :=
    memLp_one_iff_integrable.mp (hcur1 p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2)
  have hIU (p : ℕ × Fin 4) (hp : p ∈ s) : Integrable (fun y => ρ p y • u y) volume := by
    rw [hU]
    exact (HierarchyCentroidAverage.self_free_mean q L
      (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 ε ν p.2 hcur1 hcurTop).2.2.1
  have hPos : ∀ p ∈ s, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ ρ p y :=
    fun p hp => (hProb p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2).2.1
  have hM : ∀ p ∈ s, (∫ y : Plane, ρ p y)=1 :=
    fun p hp => hMass p.1 (NonselfMaterialCentroidIndexing.mem_indices.mp hp).1 p.2
  have hd := Scales.d_pos q L k
  have hτ := Scales.tau_pos q L k
  have hcd : 0 < cstar*Scales.d q L k := mul_pos hc hd
  have hRadius := NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hBall : Metric.closedBall (b i) (cstar*Scales.d q L k/4) ⊆
      Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall' (by
      have hh := Metric.mem_closedBall.mp hbi
      linarith only [hh,hRadius])
  have hCompGap := NonselfCentroidBallSpatial.active_gap hc hd b (ν k) i (hsep k hkN i)
    (fun j _ => hLocal k hkN j) hx
  have hGap : ∀ p ∈ s, ∀ᵐ y ∂(volume : Measure Plane), ρ p y ≠ 0 →
      cstar*Scales.d q L k/2 ≤ ‖x-y‖ := by
    rintro ⟨j,l⟩ hp
    have hmem := NonselfMaterialCentroidIndexing.mem_indices.mp hp
    by_cases hjk : j=k
    · subst j
      simpa only [div_mul_eq_mul_div] using
        hCompGap l (Finset.mem_erase.mpr ⟨by simpa using hmem.2,Finset.mem_univ _⟩)
    · have hRem := StoppedHierarchySeparation.active_source_gap hL hδ hδmax (Ne.symm hjk)
        Z x (hBall hx) (hcarrier j hmem.1 l)
      have hCore : cstar*Scales.d q L k ≤ max (Scales.R L k) (Scales.R L j) :=
        ((mul_le_mul_of_nonneg_right hc1 hd.le).trans_eq (one_mul _)).trans
          ((HierarchyConfigurationSpeed.d_le_radius hq (Scales.L_pos_of_log_eight_le hL).le k).trans
            (le_max_left _ _))
      exact hRem.mono (fun y hy hn =>
        (by linarith only [hCore] : cstar*Scales.d q L k/2 ≤
          max (Scales.R L k) (Scales.R L j)/2).trans (hy hn))
  have hNear := NonselfMaterialCentroidAlgebra.finite_change_near s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w
  have hRows := (NonselfMaterialCentroidAlgebra.finite_change s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w).1
  have hVe : NonselfMaterialCentroidAlgebra.velocity s a ρ=V :=
    NonselfMaterialCentroidIndexing.velocity_eq q L hkN ε ν i
  have hNear' : F=ᶠ[𝓝 x] (fun z => F₀ z+fderiv ℝ (fderiv ℝ V) z (v-w)) := by
    simpa only [hVe] using hNear
  have hSpatial (z : Plane) (hz : z ∈ Metric.closedBall (b i) (cstar*Scales.d q L k/4)) :=
    NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε ν b i Z
      (fun j hj l => memLp_one_iff_integrable.mp (hcur1 j hj l))
      (fun j hj l => (hProb j hj l).2.1) hMass hcarrier hbi (hsep k hkN i)
      (fun j _ => hLocal k hkN j) le_rfl z hz
  have hPoint := point_direction_bound hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε ν
    (fun j l => centroid (μ j l) t) i Z x hcur1 hcurTop
    (fun j hj l => (hProb j hj l).2.1) hMass hcarrier hbi hsep hLocal hx m
  have hOld : ContDiffAt ℝ (⊤ : ℕ∞) F₀ x := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (NonselfMaterialCentroidAlgebra.field s a ρ w u) x
    rw [hU]
    exact hPoint.2.1
  have hOldNorm : ‖iteratedFDeriv ℝ m F₀ x‖ ≤
      (33554432/cstar^4)*(16/cstar)^m*(m.factorial : ℝ)/
        ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
    change ‖iteratedFDeriv ℝ m (NonselfMaterialCentroidAlgebra.field s a ρ w u) x‖ ≤ _
    rw [hU]
    exact hPoint.2.2
  have hCorr := MaterialDirectionCorrection.hessian_direction_bound (hSpatial x hx).2.1 (v-w) m
  have hNew : ContDiffAt ℝ (⊤ : ℕ∞) F x :=
    NonselfMaterialCentroidAlgebra.field_smooth s a ρ u hI hIU (half_pos hcd) hGap v
  have hm : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
    exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)
  have hJet : iteratedFDeriv ℝ m F x = iteratedFDeriv ℝ m F₀ x+
      iteratedFDeriv ℝ m (fun z => fderiv ℝ (fderiv ℝ V) z (v-w)) x :=
    ((hNear'.iteratedFDeriv ℝ m).eq_of_nhds).trans
      (fun_iteratedFDeriv_add_apply (hOld.of_le hm) (hCorr.1.of_le hm))
  have hMean := TransportedHierarchyCentroidSpeed.correction_bound hT hq hL hScale hδ hδmax hc hc1 hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ
    t ht Z hcarrier hbi (hsep k hkN i) (hLocal k hkN)
  have hMean' : ‖v-V (b i)‖ ≤ (256/cstar^2)*(Scales.d q L k/Scales.tau q L k) := by
    exact hMean.2.2.2.1
  have hGrad (z : Plane) (hz : z ∈ Metric.closedBall (b i) (cstar*Scales.d q L k/4)) :
      ‖fderiv ℝ V z‖ ≤ (8192/cstar^3)/Scales.tau q L k := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 V z‖ := (norm_iteratedFDeriv_one V).symm
      _ ≤ _ := (hSpatial z hz).2.2 1 le_rfl
      _ = _ := by
        norm_num
        field_simp
        ring
  have hCenter : b i ∈ Metric.closedBall (b i) (cstar*Scales.d q L k/4) :=
    Metric.mem_closedBall_self (by positivity)
  have hMVT := (convex_closedBall (b i) (cstar*Scales.d q L k/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hSpatial z hz).2.1.differentiableAt (by simp)) hGrad hx hCenter
  have hDist : ‖b i-x‖ ≤ cstar*Scales.d q L k/4 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hx
  have hLip : ‖V (b i)-w‖ ≤ (2048/cstar^2)*(Scales.d q L k/Scales.tau q L k) := by
    apply (hMVT.trans (mul_le_mul_of_nonneg_left hDist (by positivity))).trans_eq
    field_simp
    ring
  have hSpeed : ‖v-w‖ ≤ (2304/cstar^2)*(Scales.d q L k/Scales.tau q L k) := by
    calc
      _ ≤ ‖v-V (b i)‖+‖V (b i)-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hMean' hLip
      _ = _ := by ring
  have hCorrection : ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (fderiv ℝ V) z (v-w)) x‖ ≤
      ((1179648/cstar^4)*(16/cstar)^2)*(16/cstar)^m*((m+2).factorial : ℝ)/
        ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
    apply hCorr.2.trans
    calc
      _ ≤ ((2304/cstar^2)*(Scales.d q L k/Scales.tau q L k))*
          ‖iteratedFDeriv ℝ (m+2) V x‖ := mul_le_mul_of_nonneg_right hSpeed (norm_nonneg _)
      _ ≤ ((2304/cstar^2)*(Scales.d q L k/Scales.tau q L k))*
          ((512/cstar^2)*(16/cstar)^(m+2)*((m+2).factorial : ℝ)/
            (Scales.tau q L k*(Scales.d q L k)^(m+2-1))) :=
        mul_le_mul_of_nonneg_left ((hSpatial x hx).2.2 (m+2) (by omega)) (by positivity)
      _ = _ := by
        rw [show m+2-1=m+1 by omega,pow_succ (Scales.d q L k),pow_add]
        field_simp
        ring
  refine ⟨fun p hp => (hRows p hp).1,hNew,?_⟩
  change ‖iteratedFDeriv ℝ m F x‖ ≤ _
  rw [hJet]
  have hFact : (m.factorial : ℝ) ≤ ((m+2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ m+2)
  have hLarger := hOldNorm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFact (by positivity)) (by positivity))
  calc
    _ ≤ _+_ := norm_add_le _ _
    _ ≤ _ := add_le_add hLarger hCorrection
    _ = _ := by ring

end EulerLean.Patch.NonselfMaterialWideBall
