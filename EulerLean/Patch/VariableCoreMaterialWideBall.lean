import EulerLean.Patch.VariableCoreMaterialPointBound
import EulerLean.Patch.VariableCoreCentroidSpeed

/-!
# Actual-centroid material integrals with variable geometric core allowances

Source PDF pp.28--32, the integral estimate underlying (4.5) with actual
stage-dependent core/receiver radii. SAME original canonical transport and
the INITIAL signed partition first derive current norms/probability and
the actual canonical total identity. All original signed material rows
are integrable BEFORE the genuine neighborhood affine direction change
and actual iterated spatial differentiation.

Every index retains its local sigma_j*d_j/32 carrier, and the observed
receiver remains on the ORIGINAL sigma_k*d_k/4 ball. The fixed positive
cGap only bounds those allowances from below. The frozen-point estimate
uses actual support gaps; the actual centroid correction and spatial
mean-value bound are first proved at the observed sigma_k. Only after
the receiver radius cancels are numerical coefficients compared with
cGap. No false inclusion into a smaller cGap*d_j/32 carrier is used.

The resulting exact coefficient depends ONLY on cGap, before all orders,
cutoffs, indices, stages and histories. The direction is the ORIGINAL
raw-centroid derivative, fixed in SPACE at the physical query time.
This proves all spatial orders of the original material INTEGRAL. Actual
mixed-time identification is a separate existing qualitative consumer;
no endpoint material derivative, time-infinity or common stopped regime
is assumed or asserted here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.VariableCoreMaterialWideBall
open Set Filter MeasureTheory Euler TransportMoment
open scoped Topology

theorem all_orders {T q L δ cGap : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap)
    (hMargin : Scales.h L/4 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (σ : ℕ → ℝ) (hσ : ∀ j ≤ N, cGap ≤ σ j) (hσhi : ∀ j ≤ N, σ j ≤ 1)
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
      σ j*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hLocal : ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (σ j*Scales.d q L j/32) → μ j l t y=0)
    (x : Plane) (hx : x ∈ Metric.closedBall (centroid (μ k i) t) (σ k*Scales.d q L k/4))
    (m : ℕ) :
    (∀ p ∈ NonselfMaterialCentroidIndexing.indices N k i,
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L p.1*ε p.2)*μ p.1 p.2 t y) x
        (deriv (centroid (μ k i)) t) (canonicalVelocity (Ω t))) volume) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x ∧
      ‖iteratedFDeriv ℝ m (NonselfActualCentroidMaterialBound.field q L N k ε μ Ω i t) x‖ ≤
        ((33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*
          (16/cGap)^m*((m+2).factorial : ℝ)/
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
  have hc1 : cGap ≤ 1 := (hσ k hkN).trans (hσhi k hkN)
  have hσPos : 0 < σ k := hc.trans_le (hσ k hkN)
  have hcd : 0 < cGap*Scales.d q L k := mul_pos hc hd
  have hσd : 0 < σ k*Scales.d q L k := mul_pos hσPos hd
  have hObservedMargin : Scales.h L*σ k/4 ≤ δ := by
    calc
      _ ≤ Scales.h L*1/4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hσhi k hkN) (Scales.h_pos L).le) (by norm_num)
      _ = Scales.h L/4 := by ring
      _ ≤ δ := hMargin
  have hRadius := NonselfCentroidBallSpatial.observation_radius_le hq
    (Scales.L_pos_of_log_eight_le hL).le hσPos.le hObservedMargin k
  have hBall : Metric.closedBall (b i) (σ k*Scales.d q L k/4) ⊆
      Metric.closedBall (Z+(Scales.R L k : Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall' (by
      have hh := Metric.mem_closedBall.mp hbi
      linarith only [hh,hRadius])
  have hCompGap := VariableCoreActiveGaps.receiver_gap hc (hσ k hkN) hd b (ν k) i
    (hsep k hkN i) (fun j _ => hLocal k hkN j) hx
  have hGap : ∀ p ∈ s, ∀ᵐ y ∂(volume : Measure Plane), ρ p y ≠ 0 →
      cGap*Scales.d q L k/2 ≤ ‖x-y‖ := by
    rintro ⟨j,l⟩ hp
    have hmem := NonselfMaterialCentroidIndexing.mem_indices.mp hp
    by_cases hjk : j=k
    · subst j
      simpa only [div_mul_eq_mul_div] using
        hCompGap l (Finset.mem_erase.mpr ⟨by simpa using hmem.2,Finset.mem_univ _⟩)
    · have hRem := StoppedHierarchySeparation.active_source_gap hL hδ hδmax (Ne.symm hjk)
        Z x (hBall hx) (hcarrier j hmem.1 l)
      have hCore : cGap*Scales.d q L k ≤ max (Scales.R L k) (Scales.R L j) :=
        ((mul_le_mul_of_nonneg_right hc1 hd.le).trans_eq (one_mul _)).trans
          ((HierarchyConfigurationSpeed.d_le_radius hq (Scales.L_pos_of_log_eight_le hL).le k).trans
            (le_max_left _ _))
      exact hRem.mono (fun y hy hn =>
        (by linarith only [hCore] : cGap*Scales.d q L k/2 ≤
          max (Scales.R L k) (Scales.R L j)/2).trans (hy hn))
  have hNear := NonselfMaterialCentroidAlgebra.finite_change_near s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w
  have hRows := (NonselfMaterialCentroidAlgebra.finite_change s a ρ u hI hIU hPos hM
    (half_pos hcd) hGap v w).1
  have hVe : NonselfMaterialCentroidAlgebra.velocity s a ρ=V :=
    NonselfMaterialCentroidIndexing.velocity_eq q L hkN ε ν i
  have hNear' : F=ᶠ[𝓝 x] (fun z => F₀ z+fderiv ℝ (fderiv ℝ V) z (v-w)) := by
    simpa only [hVe] using hNear
  have hSpatial (z : Plane) (hz : z ∈ Metric.closedBall (b i) (σ k*Scales.d q L k/4)) :=
    NonselfCentroidBallSpatial.bounds_on_ball hq hL hScale hδ hδmax hσPos (hσhi k hkN) hObservedMargin hkN ε hε ν b i Z
      (fun j hj l => memLp_one_iff_integrable.mp (hcur1 j hj l))
      (fun j hj l => (hProb j hj l).2.1) hMass hcarrier hbi (hsep k hkN i)
      (fun j _ => hLocal k hkN j) le_rfl z hz
  have hPoint := VariableCoreMaterialPointBound.point_direction_bound hq hL hScale hδ hδmax hc hMargin hkN ε hε ν
    (fun j l => centroid (μ j l) t) σ hσ hσhi i Z x hcur1 hcurTop
    (fun j hj l => (hProb j hj l).2.1) hMass hcarrier hbi hsep hLocal hx m
  have hOld : ContDiffAt ℝ (⊤ : ℕ∞) F₀ x := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (NonselfMaterialCentroidAlgebra.field s a ρ w u) x
    rw [hU]
    exact hPoint.2.1
  have hOldNorm : ‖iteratedFDeriv ℝ m F₀ x‖ ≤
      (33554432/cGap^4)*(16/cGap)^m*(m.factorial : ℝ)/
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
  have hMean := VariableCoreCentroidSpeed.bound hT hq hL hScale hδ hδmax hc (hσ k hkN) (hσhi k hkN) hMargin
    hkN ε hε i hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hsupp hμ
    t ht Z hcarrier hbi (hsep k hkN i) (hLocal k hkN)
  have hMean' : ‖v-V (b i)‖ ≤ (256/cGap^2)*(Scales.d q L k/Scales.tau q L k) := by
    exact hMean.2.2.2.1
  have hGrad (z : Plane) (hz : z ∈ Metric.closedBall (b i) (σ k*Scales.d q L k/4)) :
      ‖fderiv ℝ V z‖ ≤ (8192/(σ k)^3)/Scales.tau q L k := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 V z‖ := (norm_iteratedFDeriv_one V).symm
      _ ≤ _ := (hSpatial z hz).2.2 1 le_rfl
      _ = _ := by
        norm_num
        field_simp
        ring
  have hCenter : b i ∈ Metric.closedBall (b i) (σ k*Scales.d q L k/4) :=
    Metric.mem_closedBall_self (by positivity)
  have hMVT := (convex_closedBall (b i) (σ k*Scales.d q L k/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hSpatial z hz).2.1.differentiableAt (by simp)) hGrad hx hCenter
  have hDist : ‖b i-x‖ ≤ σ k*Scales.d q L k/4 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hx
  have hLipLocal : ‖V (b i)-w‖ ≤ (2048/(σ k)^2)*(Scales.d q L k/Scales.tau q L k) := by
    apply (hMVT.trans (mul_le_mul_of_nonneg_left hDist (by positivity))).trans_eq
    field_simp
    ring
  have hLip : ‖V (b i)-w‖ ≤ (2048/cGap^2)*(Scales.d q L k/Scales.tau q L k) := by
    apply hLipLocal.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le (hσ k hkN) 2)
  have hSpeed : ‖v-w‖ ≤ (2304/cGap^2)*(Scales.d q L k/Scales.tau q L k) := by
    calc
      _ ≤ ‖v-V (b i)‖+‖V (b i)-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hMean' hLip
      _ = _ := by ring
  have hUniformSpatial (z : Plane) (hz : z ∈ Metric.closedBall (b i) (σ k*Scales.d q L k/4))
      (n : ℕ) (hn : 1 ≤ n) :
      ‖iteratedFDeriv ℝ n V z‖ ≤ (512/cGap^2)*(16/cGap)^n*(n.factorial : ℝ)/
        (Scales.tau q L k*(Scales.d q L k)^(n-1)) := by
    apply ((hSpatial z hz).2.2 n hn).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul
    · exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le (hσ k hkN) 2)
    · exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) hc (hσ k hkN)) n
    · positivity
    · positivity
  have hCorrection : ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (fderiv ℝ V) z (v-w)) x‖ ≤
      ((1179648/cGap^4)*(16/cGap)^2)*(16/cGap)^m*((m+2).factorial : ℝ)/
        ((Scales.tau q L k)^2*(Scales.d q L k)^m) := by
    apply hCorr.2.trans
    calc
      _ ≤ ((2304/cGap^2)*(Scales.d q L k/Scales.tau q L k))*
          ‖iteratedFDeriv ℝ (m+2) V x‖ := mul_le_mul_of_nonneg_right hSpeed (norm_nonneg _)
      _ ≤ ((2304/cGap^2)*(Scales.d q L k/Scales.tau q L k))*
          ((512/cGap^2)*(16/cGap)^(m+2)*((m+2).factorial : ℝ)/
            (Scales.tau q L k*(Scales.d q L k)^(m+2-1))) :=
        mul_le_mul_of_nonneg_left (hUniformSpatial x hx (m+2) (by omega)) (by positivity)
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

end EulerLean.Patch.VariableCoreMaterialWideBall
