import EulerLean.Patch.NonselfGradientMixedDerivatives
import EulerLean.Patch.OffSourceMaterialContinuity
import EulerLean.Patch.MaterialStreamHessian

/-!
# Closed original nonself material-integral rate at the true centroid average

Source PDF pp.30--32,(4.3)--(4.5). SAME original canonical-total/tag
transport derives actual centroid velocity averages, their closed C0,
strong tag L1 and joint canonical velocity C0. Actual stopped geometry
constructs ONE compact active tube per original source BEFORE all closed
time/receiver queries. Original signed material rows are integrable
before their finite sum is proved continuous on that CLOSED tube.

This separate integral-rate function retains ALL remote sources and the
THREE companion patches, with only the observed core omitted. It agrees
with the ORIGINAL actual material Jacobian only at INTERIOR times. No
endpoint global fderiv, joint-time infinity, supplied rate/jet/compact
tube, initial partition or current norm certificate is asserted. All
original density, velocity and closed spatial field values are retained.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NonselfClosedMaterialRate
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def rate (q L : ℝ) (N n : ℕ) (i : Fin 4) (ε : Fin 4 → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (Ω : ℝ → Plane → ℝ)
    (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p
      (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)+
    CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i p
      (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)

theorem properties {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let C := {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧
      p.2 ∈ Metric.closedBall (centroid (μ n i) p.1) r}
    (∀ p ∈ C, ∀ k ≤ N, ∀ j : Fin 4, k ≠ n ∨ j ≠ i →
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2
        (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)
        (canonicalVelocity (Ω p.1))) volume) ∧
      ContinuousOn (rate q L N n i ε μ Ω) C ∧
      ∀ p ∈ PhysicalMovingBallGradientC1.domain T r (centroid (μ n i)),
        MaterialStreamHessian.materialJacobian
          (fun z => HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j z.1) z.2)
          (deriv (centroid (μ n i)) p.1) p=rate q L N n i ε μ Ω p := by
  let C := {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧
    p.2 ∈ Metric.closedBall (centroid (μ n i) p.1) r}
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hRef := TransportedCanonicalReference.bounds (q := 3)
    (M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  have hTubes := NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr
    hRef.1.continuous.continuousOn (fun j => centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  have hu := (TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)).1
  have hTotal : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hTotal] at hu
  let clock : C → Icc (0 : ℝ) T := fun p => ⟨p.1.1,p.2.1⟩
  have hClock : Continuous clock := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hVelocity : Continuous (fun p : C × Plane => canonicalVelocity (Ω p.1.1.1) p.2) :=
    hu.comp_continuous (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2.1,mem_univ _⟩)
  have hAverage : Continuous (fun p : C => centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1.1) :=
    (hCentroid i).1.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)
  have hEach (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) :
      (∀ p ∈ C, Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2
        (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)
        (canonicalVelocity (Ω p.1))) volume) ∧
      ContinuousOn (fun p : ℝ × Plane => ∫ y : Plane, ExteriorMaterialRate.materialDensity
        (fun z => (Scales.Gamma q L k*ε j)*μ k j p.1 z) p.2
        (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)
        (canonicalVelocity (Ω p.1)) y) C := by
    obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
    have hm (t : Icc (0 : ℝ) T) : MemLp (μ k j t) 1 volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j)
        (memLp_one_iff_integrable.mpr (h1 k hk j)) t t.property).1
    have hStrong : Continuous (fun t : Icc (0 : ℝ) T => (hm t).toLp (μ k j t)) :=
      Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr k hk j)
        (memLp_one_iff_integrable.mpr (h1 k hk j))
    have hR := OffSourceMaterialContinuity.continuous_material_rate hK hgap
      (fun p : C => μ k j p.1.1) (fun p => hm (clock p)) (hStrong.comp hClock)
      (fun p : C => p.1.2)
      (fun p : C => centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1.1)
      (continuous_snd.comp continuous_subtype_val) hAverage
      (fun p : C => fun y => canonicalVelocity (Ω p.1.1) y) hVelocity
      (fun p => hTube p.1.1 p.2.1 p.1.2 p.2.2)
    refine ⟨?_,?_⟩
    · intro p hp
      apply ((hR.1 ⟨p,hp⟩).smul (Scales.Gamma q L k*ε j)).congr
      filter_upwards with y
      simp only [Pi.smul_apply,ExteriorMaterialRate.materialDensity,mul_smul]
    · apply continuousOn_iff_continuous_domRestrict.mpr
      simpa only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul] using!
        hR.2.const_smul (Scales.Gamma q L k*ε j)
  have hRows : ∀ p ∈ C, ∀ k ≤ N, ∀ j : Fin 4, k ≠ n ∨ j ≠ i →
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2
        (centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1)
        (canonicalVelocity (Ω p.1))) volume :=
    fun p hp k hk j hne => (hEach k hk j hne).1 p hp
  have hRate : ContinuousOn (rate q L N n i ε μ Ω) C := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro k hk
      have hkm := Finset.mem_erase.mp hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hkm.2)
      exact continuousOn_finsetSum _ (fun j _ => (hEach k hkN j (Or.inl hkm.1)).2)
    · exact continuousOn_finsetSum _ (fun j hj =>
        (hEach n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).2)
  have hActual := TransportedNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N n hnN i ε hr hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  refine ⟨hRows,hRate,?_⟩
  intro p hp
  have hJet := (hActual.2.2 p hp (deriv (centroid (μ n i)) p.1)).2.2
  have hDirection : deriv (centroid (μ n i)) p.1=
      centroidRate (μ n i) (fun t => canonicalVelocity (Ω t)) p.1 :=
    ((hCentroid i).2.2.2.1 p.1 hp.1).deriv
  rw [hDirection] at hJet ⊢
  exact hJet

end EulerLean.Patch.NonselfClosedMaterialRate
