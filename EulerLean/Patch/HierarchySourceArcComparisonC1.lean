import EulerLean.Patch.HierarchyCenteredCentroidErrorC1
import EulerLean.Patch.HierarchyNormalizedSourceHessianAt
import EulerLean.Vortex.SourceArcTrajectoryComparison

/-!
# Actual transported hierarchy centroids compared with the SAME fixed arc

Source PDF pp.60--61, Lemma5.8. ONE isolated reference fixes arc constants
before all finite histories, entry times and fixed common rotations.
The SAME original canonical flow and initial tagged partition derive
actual normalized centroid AC and true interior jets. The current stopped
arc tube supplies all interaction gaps and diameter. Genuine weighted
variance rows and the literal normalized Hessian estimate precede the
actual centered remainder bound and finite-trajectory Gronwall.

Current carrier and summed-variance bounds are honest provisional inputs
only on the provided entry interval. No geometry before entry, desired
centroid jet, error certificate, phase selection, nonexit or crossing is
assumed or constructed. The normalized spatial density has divisor ONE.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcComparisonC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

theorem exists_constants {Tplus a : ℝ} (hTplus : 0≤Tplus) (ha : a<0)
    (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈Vortex.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      (∀ y : Configuration,
        Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
          (fun s => centralState (u s).1 (u s).2))≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
          ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar) ∧
      ∀ (T q L δ S tin : ℝ), 0<T → 3≤q → Real.log 8≤L →
        Real.log 2≤3*Scales.alpha q*L → 0<δ → δ≤1/64 →
        S∈Icc (0 : ℝ) Tplus → 0≤tin →
      ∀ (n N : ℕ), n≤N → tin+Scales.tau q L n*S≤T →
      ∀ (Ω : ℝ→Plane→ℝ) (Ω₀ : Plane→ℝ) (X Y : ℝ→Plane→Plane),
        Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y →
        Flow.ExactTransportOn T Ω Ω₀ X → MemLp Ω₀ 1 volume → MemLp Ω₀ ⊤ volume →
      ∀ (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ),
        (∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X) →
        (Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀) →
        (∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume) →
        (∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume) →
        (∀ k≤N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ k j x) →
        (∀ k≤N, ∀ j, (∫ x : Plane, μ₀ k j x)=1) →
        (∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j)) →
        (∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
          (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) →
      ∀ θ∈Icc (0 : ℝ) (2*Real.pi), ∀ r : ℝ, 0<r → r≤cstar/4 →
        4*(Scales.d q L n*r)<δ*Scales.R L n →
      ∀ (Z : ℝ→Plane) (Cvar η : ℝ), 0≤Cvar → 0≤η →
      let d:=Scales.d q L n
      let τ:=Scales.tau q L n
      let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
      let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
      let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
      let y:=fun s j=>centers ν j s
      let Yc:=fun s j=>y s j-SourceRigidResidual.mean (y s)
      let E:=fun s=>SourceCenteredPointError.remainder (Vn s) (y s)
        (fun j=>deriv (centroid (ν j)) s-
          PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j)
      let ρ:=128*Cstar*τ*Scales.h L^Scales.beta q+
        2*(1024/(2*cstar)^3+256*(Scales.h L)^3)*Cvar*η^2
      (∀ s∈Ioo (0 : ℝ) S, ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.closedBall (Z s+(Scales.R L k : Plane)) (δ*Scales.R L k) →
          μ k j (time tin τ s) x=0) →
      (∀ s∈Ioo (0 : ℝ) S, ∀ j, centers (μ n) j (time tin τ s)∈
        Metric.closedBall (Z s+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      (∀ s∈Ioo (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x∉Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ s∈Ioo (0 : ℝ) S, (∑ j,CorrectedEnergyStatic.variance (ν j s))≤Cvar*η^2) →
      (∀ s∈Icc (0 : ℝ) S, Metric.infDist (Yc s)
        (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤2*δarc) →
      (∀ j, AbsolutelyContinuousOnInterval (fun s=>Yc s j) 0 S) ∧
        (∀ s∈Ioo (0 : ℝ) S,
          (∀ j, Integrable (fun x : Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
          HasDerivAt Yc (SourceArcFieldLipschitz.centeredField (Yc s)+E s) s ∧ ‖E s‖≤ρ) ∧
        ∀ s∈Icc (0 : ℝ) S,
          let R:=SourceArcCenteredReference.reference (Circle.exp θ) u
          ‖Yc s-R s‖≤(‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) ∧
          Metric.infDist (Yc s)
            (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤
            (‖Yc 0-R 0‖+s*ρ)*Real.exp ((3/cstar^2)*s) := by
  obtain ⟨δa,hδa,c,hc,hchi,C,hC,hGeom,hCompare⟩ :=
    SourceArcTrajectoryComparison.exists_constants hTplus ha u hu hfree
  refine ⟨δa,hδa,c,hc,hchi,C,hC,hGeom,?_⟩
  intro T q L δ S tin hT hq hL hScale hδ hδmax hS htin n N hnN hEnd
    Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    θ hθ r hr hrc hMargin Z Cvar η hCvar hη
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun s j=>centers ν j s
  let Yc:=fun s j=>y s j-SourceRigidResidual.mean (y s)
  let E:=fun s=>SourceCenteredPointError.remainder (Vn s) (y s)
    (fun j=>deriv (centroid (ν j)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j)
  let ρ:=128*C*τ*Scales.h L^Scales.beta q+
    2*(1024/(2*c)^3+256*(Scales.h L)^3)*Cvar*η^2
  intro hcarrier hCenters hsupp hVar hTube
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hh : 0<Scales.h L:=Scales.h_pos L
  have hε (j : Fin 4) : |strength j|=1:=by fin_cases j <;> norm_num [strength]
  have hyAC (j : Fin 4) : AbsolutelyContinuousOnInterval (fun s=>y s j) 0 S:=
    (SourceNormalizedCentroidC1.source_data hT hd hτ hS.1 htin hEnd hflow hΩtr hΩ1 hΩTop
      (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hCS n hnN j) (hμ n hnN j)).1
  have hMeanAC : AbsolutelyContinuousOnInterval (fun s=>SourceRigidResidual.mean (y s)) 0 S:=by
    convert! ((((hyAC 0).add (hyAC 1)).add (hyAC 2)).add (hyAC 3)).const_smul ((4:ℝ)⁻¹) using 1
    funext s
    simp only [Pi.add_apply,SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
    ring
  have hYAC (j : Fin 4) : AbsolutelyContinuousOnInterval (fun s=>Yc s j) 0 S:=
    (hyAC j).sub hMeanAC
  have hDiff (s : ℝ) (i j : Fin 4) : Yc s i-Yc s j=y s i-y s j:=by
    dsimp only [Yc]
    rw [sub_sub_sub_comm,sub_self,sub_zero]
  have hActual (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) :
      (∀ j, Integrable (fun x : Plane=>ν j s x*‖x-centers ν j s‖^2) volume) ∧
      HasDerivAt Yc (SourceArcFieldLipschitz.centeredField (Yc s)+E s) s ∧ ‖E s‖≤ρ:=by
    have hGeo:=hGeom (Yc s) (hTube s (Ioo_subset_Icc_self hs))
    have hSep (i j : Fin 4) (hji : j≠i) : 2*c≤‖centers ν i s-centers ν j s‖:=by
      have hh:=hGeo.1 i j (Ne.symm hji)
      rwa [hDiff] at hh
    have hDiam (i j : Fin 4) : ‖y s i-y s j‖≤2*C:=by
      have hh:=hGeo.2 i j
      rwa [hDiff] at hh
    have hCentered:=HierarchyCenteredCentroidErrorC1.centered_error hT hq hL hScale hδ hδmax
      hnN hS.1 htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
      s hs (Z s) (hcarrier s hs) (hCenters s hs) r (2*c) hr (by positivity)
      (by linarith only [hrc]) hMargin (hsupp s hs) hSep (2*C) (by linarith only [hC]) hDiam
    have ht : time tin τ s∈Icc (0 : ℝ) T:=by
      dsimp only [time]
      have hsC:=Ioo_subset_Icc_self hs
      exact ⟨add_nonneg htin (mul_nonneg hτ.le hsC.1),
        by linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le,hEnd]⟩
    have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hnN hMargin
      strength hε hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht (Z s)
      (hcarrier s hs) (hCenters s hs)
    have hVar0 : 0≤∑ j,CorrectedEnergyStatic.variance (ν j s):=by
      apply Finset.sum_nonneg
      intro j _hj
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
        (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
      have hNpos : ∀ᵐ x ∂(volume : Measure Plane), 0≤ν j s x:=by
        filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hp.2.1]
          with x hx
        exact mul_nonneg (by positivity : 0≤d^2/1) hx
      exact integral_nonneg_of_ae (hNpos.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
    have hRate:=hCentered.2.2.2
    have hCoeff : (1024/(2*c)^3+
        SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,CorrectedEnergyStatic.variance (ν j s))≤
        (1024/(2*c)^3+256*(Scales.h L)^3)*(Cvar*η^2):=by
      exact mul_le_mul (add_le_add le_rfl hH.2.2.2) (hVar s hs) hVar0 (by positivity)
    refine ⟨hCentered.1,hCentered.2.2.1,?_⟩
    change ‖E s‖≤_ at hRate
    dsimp only [ρ]
    nlinarith only [hRate,hCoeff]
  have hρ : 0≤ρ:=by dsimp only [ρ];positivity
  have hDY : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt Yc (SourceArcFieldLipschitz.centeredField (Yc s)+E s) s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hActual s hs).2.1
  have hE : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), ‖E s‖≤ρ:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hActual s hs).2.2
  exact ⟨hYAC,hActual,hCompare θ hθ S hS Yc E ρ hρ hYAC hDY hE hTube⟩

end EulerLean.Patch.HierarchySourceArcComparisonC1
