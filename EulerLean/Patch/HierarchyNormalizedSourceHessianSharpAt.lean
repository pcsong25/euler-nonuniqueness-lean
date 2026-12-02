import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Scales.ExteriorClockCosts

/-!
# Sharp normalized source Hessian at one original closed-time query

Source PDF pp.23--24,31,35--36. The SAME original canonical-total and
all-tag transports, INITIAL partition/one/top/probability data and honest
CURRENT geometry derive the actual remote field identity and true
weighted centroid identity before spatial differentiation. No reference
path, geometry before the query, initial compactness, joint density ASM,
current membership, Hessian norm or temporal jet is an input.

The actual current spatially smooth remote slice and strict receiving
margin give genuine physical AND normalized raw norm finiteness and
membership before toReal. The original physical Hessian envelope on the
whole configuration region bounds the physical receiver-union norm.
Its EXACT tau*d norm scaling and exact source clock identity then yield
Hn<=256*positionRatio^3 before its old Hn<=256*h^3 coarsening.
All four old outputs remain, including n=0. The receiver is the entire actual union.
Only the queried original time must belong to [0,T], including T=0;
no global-in-time stopped geometry or endpoint time derivative is used.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceHessianSharpAt
open Set Filter MeasureTheory Euler MaterialStreamHessian ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem bound_at {T q L δ r : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r)
    {n N : ℕ} (hnN : n≤N) (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
    (ε : Fin 4→ℝ) (hε : ∀ j, |ε j|=1)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ k j x)
    (hmass : ∀ k≤N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (tin s : ℝ) (ht : time tin (Scales.tau q L n) s∈Icc (0 : ℝ) T) (Z : Plane)
    (hcarrier : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) →
        μ k j (time tin (Scales.tau q L n) s) x=0)
    (hCenters : ∀ j, centers (μ n) j (time tin (Scales.tau q L n) s)∈
      Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
    let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s
    eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
        ((volume : Measure Plane).restrict Nn)<⊤ ∧
      MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
        ((volume : Measure Plane).restrict Nn) ∧
      0≤SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s ∧
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s≤256*(Scales.h L)^3 ∧
      SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s≤256*(Scales.positionRatio q L n)^3 := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let b:=centers (μ n)
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  let W:=velocity tin τ d V
  let U:=Metric.ball (Z+(Scales.R L n : Plane)) (2*δ*Scales.R L n)
  let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) s
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hp (k : ℕ) (hk : k≤N) (j : Fin 4) :=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk j t ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hSlice : Vn s=W s:=by
    funext y
    exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε
      hflow hΩtr μ μ₀ htr hInit h1 hTop tin s ht y).2.2.2.2
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (V t) U:=
    (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax ε
      (fun k j=>μ k j t) Z (fun k hk j=>(hp k hk j).1) hcarrier).1
  have hReceive (j : Fin 4) (x : Plane)
      (hx : x∈Metric.closedBall (b j t) (d*(2*r))) : x∈U:=by
    have htri:=dist_triangle x (b j t) (Z+(Scales.R L n : Plane))
    have hxc:=Metric.mem_closedBall.mp hx
    have hbc:=Metric.mem_closedBall.mp (hCenters j)
    change dist x (Z+(Scales.R L n : Plane))<2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  have hNorms:=SourceNormalizationNormsC1.spatial_norms (τ:=τ) hd (Scales.Gamma_pos q L n) rfl
    (by positivity : 0<2*r) tin s b V Metric.isOpen_ball hSmooth hReceive
  have hbn (j : Fin 4) : centers ν j s=SourceNormalizationJetsC1.centers tin τ d b j s:=
    (HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow μ μ₀ htr hTop
      tin s ht Z δ (hcarrier n hnN) j).2.2
  have hUnion : Nn=SourceExteriorNormIdentification.neighborhood (2*r)
      (SourceNormalizationJetsC1.centers tin τ d b) s:=by
    dsimp only [Nn,SourceExteriorNormIdentification.neighborhood]
    simp_rw [hbn]
  have hRaw : eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume : Measure Plane).restrict Nn)<⊤:=by
    change eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ _<⊤
    rw [hSlice,hUnion]
    exact hNorms.2.2.2.1
  have hMem : MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
      ((volume : Measure Plane).restrict Nn):=by
    change MemLp (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ _
    rw [hSlice,hUnion]
    exact hNorms.2.2.2.2.2.2.2.2.2.1
  have hα : 0<Scales.alpha q:=Scales.alpha_pos hq
  have hh : 0<Scales.h L:=Scales.h_pos L
  have hClock : τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))≤(Scales.h L)^3:=by
    rw [Scales.ExteriorClockCosts.hessian_instantaneous_clock_eq hq,←Real.rpow_natCast (Scales.h L) 3]
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one
        (Scales.L_pos_of_log_eight_le hL).le (by positivity : 0≤6*Scales.alpha q) n)
        (Real.rpow_pos_of_pos (Scales.h_pos L) (3 : ℝ)).le
  let Np:=SourceExteriorNormIdentification.neighborhood (d*(2*r)) b t
  let EH:=256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
  have hR : 0<Scales.R L n:=Scales.R_pos L n
  have hEH : 0≤EH:=by dsimp only [EH];positivity
  have hNMeas : MeasurableSet Np:=(isOpen_iUnion (fun _=>Metric.isOpen_ball)).measurableSet
  have hDominated:=eLpNormEssSup_le_of_ae_bound
    (f:=fun x:Plane=>spatialHessian (Function.uncurry V) (t,x))
    ((ae_restrict_mem (μ:=(volume : Measure Plane)) hNMeas).mono (fun x hx=>by
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact PhysicalHierarchySourceSpatialBounds.hessian_bound_all_indices hq hL hδ.le hδmax hnN ε hε
        (fun k j=>μ k j t) Z x (fun k hk j=>(hp k hk j).1)
        (fun k hk j=>(hp k hk j).2.1) (fun k hk j=>(hp k hk j).2.2.trans (hmass k hk j))
        hcarrier (hReceive j x (Metric.ball_subset_closedBall hj))))
  rw [←eLpNorm_exponent_top] at hDominated
  have hPhysicalCap : SourceExteriorNormIdentification.hessianNorm (d*(2*r)) b V t≤EH:=
    ENNReal.toReal_le_of_le_ofReal hEH hDominated
  have hExact : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s=
      (τ*d)*SourceExteriorNormIdentification.hessianNorm (d*(2*r)) b V t:=by
    change (eLpNorm (fderiv ℝ (fderiv ℝ (Vn s))) ⊤ ((volume:Measure Plane).restrict Nn)).toReal=_
    rw [hSlice,hUnion]
    exact hNorms.2.2.2.2.2.2.2.2.2.2.2
  have hRadiusCube : (Scales.R L n^(2*Scales.alpha q))^3=Scales.R L n^(6*Scales.alpha q):=by
    rw [←Real.rpow_mul_natCast hR.le]
    congr 1
    ring
  have hClockSharp : τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))=
      (Scales.positionRatio q L n)^3:=by
    rw [Scales.ExteriorClockCosts.hessian_instantaneous_clock_eq hq,
      Scales.positionRatio_eq_rpow hq,mul_pow]
    simp only [Real.rpow_ofNat,hRadiusCube]
  have hSharp : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s≤
      256*(Scales.positionRatio q L n)^3:=by
    rw [hExact]
    calc
      _≤(τ*d)*EH:=mul_le_mul_of_nonneg_left hPhysicalCap (mul_pos hτ hd).le
      _=256*(τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by dsimp only [EH];ring
      _=256*(Scales.positionRatio q L n)^3:=by rw [hClockSharp]
  refine ⟨hRaw,hMem,ENNReal.toReal_nonneg,?_,hSharp⟩
  rw [hExact]
  calc
    _≤(τ*d)*EH:=mul_le_mul_of_nonneg_left hPhysicalCap (mul_pos hτ hd).le
    _=256*(τ*d*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by dsimp only [EH];ring
    _≤256*(Scales.h L)^3:=mul_le_mul_of_nonneg_left hClock (by norm_num)

end EulerLean.Patch.HierarchyNormalizedSourceHessianSharpAt
