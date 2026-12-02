import EulerLean.Patch.ArcSourceDefectAlgebra
import EulerLean.Patch.HierarchyNormalizedSourceHessianAt
import EulerLean.Patch.SourceRestartedNormalizedTransportC1
import EulerLean.Patch.SourceNormalizedCentroidErrorC1
import EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
import EulerLean.Patch.SourceMeanCenterC0
import EulerLean.Scales.ReferenceBoxSmall

/-!
# Actual zero-rotation source defect on a stopped separated arc

Source PDF pp.35--36. The SAME original canonical family is sampled at
ANY original entry time tin+tau*s. Genuine normalized RLF/transport and
initial memberships give closed canonical/exterior C0. Actual original
centroid regularity gives normalized centroid AC; these derive literal
W L1 FIRST using ONLY separation on the current arc, not before tin.

The original transport averaging theorem gives actual centroid jets and
actual errors. The true derivative of their arithmetic mean is retained.
All three internal point rows cost 3/c, remote variation costs 2*C*A
from the diameter on ONE convex region, and the actual averaging error
E=(1024/(2*c)^3+Hn)*sumVar enters EXACTLY ONCE. Hn is the ACTUAL norm,
with its raw finiteness/cap derived from geometry only at each query.

The allowance depends only on the PRIOR arc gap, diameter and duration.
AFTER a provisional variance constant is fixed, the existing uniform
reference-box decay gives ONE eventual L threshold before ALL indices
and histories. Its explicit scalar smallness guard yields every closed
prefix integral bound; no desired W/norm/jet/integrability, improved
concentration, phase or future crossing is an incoming certificate.
The original elapsed age is not reset. S=0 is covered legitimately.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcDefectC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

def allowance (c C Tplus : ℝ) : ℝ:=10+Tplus*(3/c+2*C+1)

theorem eventually_error_small {q c Cvar : ℝ} (hq : 3≤q) (hc : 0<c) (hCvar : 0≤Cvar) :
    ∀ᶠ L:ℝ in atTop, 0<L ∧ ∀ n:ℕ,
      Cvar*(1024/(2*c)^3+256)*(Scales.eta q L n)^2<1 := by
  have hK : 0≤Cvar*(1024/(2*c)^3+256):=by positivity
  filter_upwards [Scales.ReferenceBox.eventually_all_small (ε:=1) hq hK (by norm_num)] with L hL
  refine ⟨hL.1,fun n=>?_⟩
  have hη : (Scales.eta q L n)^2≤Scales.ReferenceBox.width q L n:=by
    dsimp only [Scales.ReferenceBox.width]
    exact le_add_of_nonneg_left (mul_nonneg (Scales.tau_pos q L n).le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
  exact (mul_le_mul_of_nonneg_left hη hK).trans_lt (hL.2 n)

theorem exists_error_threshold {q c Cvar : ℝ} (hq : 3≤q) (hc : 0<c) (hCvar : 0≤Cvar) (L₀:ℝ) :
    ∃ Larc:ℝ, L₀≤Larc ∧ Real.log 8≤Larc ∧ ∀ L:ℝ, Larc≤L → ∀ n:ℕ,
      Cvar*(1024/(2*c)^3+256)*(Scales.eta q L n)^2<1 := by
  obtain ⟨A,hA⟩:=eventually_atTop.mp (eventually_error_small hq hc hCvar)
  refine ⟨max (max L₀ (Real.log 8)) A,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro L hL
  exact (hA L ((le_max_right _ _).trans hL)).2

theorem bounds {T q L δ r c C Cvar S Tplus : ℝ} (hT : 0<T) (hq : 3≤q)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r) (hcsep : 0<c) (hC : 0≤C) (_hCvar : 0≤Cvar)
    (hrl : r≤(2*c)/8) (hS : 0≤S) (hST : S≤Tplus)
    {n N : ℕ} (hnN : n≤N) (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
    (hSmall : Cvar*(1024/(2*c)^3+256)*(Scales.eta q L n)^2≤1)
    {tin : ℝ} (htin : 0≤tin) (hEnd : tin+Scales.tau q L n*S≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane), 0≤μ₀ k j x)
    (hmass : ∀ k≤N, ∀ j, (∫ x:Plane,μ₀ k j x)=1)
    (hcompact : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
    let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
      (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) 0 s:ℝ)
    ∀ Z:ℝ→Plane,
      (∀ s∈Icc (0:ℝ) S, ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
        x∉Metric.closedBall (Z s+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ s∈Icc (0:ℝ) S, ∀ j, centers (μ n) j (time tin τ s)∈
        Metric.closedBall (Z s+(Scales.R L n:Plane)) (δ*Scales.R L n)) →
      (∀ s∈Icc (0:ℝ) S, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
        x∉Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ s∈Icc (0:ℝ) S, ∀ i j, j≠i → 2*c≤‖centers ν i s-centers ν j s‖) →
      (∀ s∈Icc (0:ℝ) S, ∀ i j, ‖centers ν i s-centers ν j s‖≤2*C) →
      (∀ s∈Icc (0:ℝ) S, (∑ j,CorrectedEnergyStatic.variance (ν j s))≤Cvar*(Scales.eta q L n)^2) →
      Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
        (∀ s∈Ioo (0:ℝ) S, Wn s≤3/c+2*C*(64*τ*Scales.h L^Scales.beta q)+
          (1024/(2*c)^3+Hn s)*(∑ j,CorrectedEnergyStatic.variance (ν j s))) ∧
        ∀ σ∈Icc (0:ℝ) S,
          (∫ s in 0..σ,Wn s)≤σ*(3/c+2*C+1) ∧
          (∫ s in 0..σ,Wn s)<allowance c C Tplus := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  let Wn:=fun s=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
    (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) 0 s:ℝ)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hε (j:Fin 4) : |strength j|=1:=by fin_cases j <;> norm_num [strength]
  intro Z hcarrier hCenters hsupp hsep hdiam hVar
  have hCent (j:Fin 4):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hcompact n hnN j) (hμ n hnN j)
  obtain ⟨hNF,_hNC,_hNtotal,hNtags,_hNjoint,_hNtotalInitial,hNinitial,_hNrows,hUnC,_hNspeed⟩:=
    SourceRestartedNormalizedTransportC1.source_data hd (Scales.Gamma_pos q L n) rfl htin hS hEnd
      hflow hΩtr hΩ1 hΩTop (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) (hμ n hnN)
  have hCluster:=TransportedClusterCanonicalRegularity.source_field_inputs hS strength hNF hNtags
    (fun j=>(hNinitial j).1) (fun j=>(hNinitial j).2)
  have hVnC : ContinuousOn (Function.uncurry Vn) (Icc (0:ℝ) S ×ˢ univ):=hUnC.sub hCluster.1
  have hb (j:Fin 4) : AbsolutelyContinuousOnInterval (centers ν j) 0 S:=(hCent j).1
  have hZeroAC : AbsolutelyContinuousOnInterval (0:ℝ→ℝ) 0 S:=
    (contDiff_const : ContDiff ℝ 1 (0:ℝ→ℝ)).contDiffOn.absolutelyContinuousOnInterval
  have hWI : Integrable Wn ((volume:Measure ℝ).restrict (Icc 0 S)):=by
    by_cases hSp : 0<S
    · exact SourceMeanCenterC0.integrable_sourceDefect strength hSp (by positivity : 0<2*c) hb hsep hZeroAC
        (S:=fun _=>Icc (0:ℝ) S ×ˢ univ) (fun _=>hVnC) (fun s hs _=>⟨hs,mem_univ _⟩)
    · have hS0 : S=0:=le_antisymm (le_of_not_gt hSp) hS
      simp only [hS0,Icc_self,Measure.restrict_singleton,measure_singleton,zero_smul,integrable_zero_measure]
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  have hSharp (s:ℝ) (hs:s∈Ioo (0:ℝ) S) :
      0≤(∑ j,CorrectedEnergyStatic.variance (ν j s)) ∧ Hn s≤256*(Scales.h L)^3 ∧
      Wn s≤3/c+2*C*(64*τ*Scales.h L^Scales.beta q)+
        (1024/(2*c)^3+Hn s)*(∑ j,CorrectedEnergyStatic.variance (ν j s)):=by
    have hsC:=Ioo_subset_Icc_self hs
    have ht:=hTime s hsC
    let U:=Metric.ball (Z s+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
    let Vp:=ClusterVarianceDynamics.exteriorField (fun j=>Scales.Gamma q L n*strength j) (μ n)
      (fun t=>canonicalVelocity (Ω t))
    let Vsn:=velocity tin τ d Vp
    have hCurrent (k:ℕ) (hk:k≤N) (j:Fin 4) : Integrable (μ k j (time tin τ s)) volume:=
      memLp_one_iff_integrable.mp
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) _ ht).1
    have hVp : Vp (time tin τ s)=HierarchyExteriorFiniteGradient.field q L N n strength
        (fun k j=>μ k j (time tin τ s)):=by
      funext x
      exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN strength hflow hΩtr μ μ₀
        htr hInit h1 hTop _ ht x).2.2
    have hSlice : ContDiffOn ℝ (⊤:ℕ∞) (Vp (time tin τ s)) U:=by
      rw [hVp]
      exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
        (fun k j=>μ k j (time tin τ s)) (Z s) hCurrent (hcarrier s hsC)).1
    have hReceive (j:Fin 4) (x:Plane)
        (hx:x∈Metric.closedBall (centers (μ n) j (time tin τ s)) (d*(2*r))) : x∈U:=by
      have htri:=dist_triangle x (centers (μ n) j (time tin τ s)) (Z s+(Scales.R L n:Plane))
      have hxc:=Metric.mem_closedBall.mp hx
      have hbc:=Metric.mem_closedBall.mp (hCenters s hsC j)
      change dist x (Z s+(Scales.R L n:Plane))<2*δ*Scales.R L n
      nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
    have hError:=SourceNormalizedCentroidErrorC1.bound_at (τ:=τ) hT hd (Scales.Gamma_pos q L n) rfl hS htin hEnd
      hflow hΩtr hΩ1 hΩTop strength hε (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN)
      (hpos n hnN) (hmass n hnN) (hcompact n hnN) (hμ n hnN) s hs hr (by positivity : 0<2*c) hrl
      (hsupp s hsC) (hsep s hsC) Metric.isOpen_ball hSlice hReceive
    have hW : Vsn s=Vn s:=funext (fun x=>(hError.1 x).symm)
    have hHN : SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vsn s=Hn s:=by
      change (eLpNorm (fderiv ℝ (fderiv ℝ (Vsn s))) ⊤ _).toReal=_
      rw [hW]
      rfl
    have hPoint (i:Fin 4) : PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vsn s i=
        PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s i:=by
      simp only [PrescribedExteriorTransport.sourcePointVelocity,hW]
    have hI (j:Fin 4) : 0≤CorrectedEnergyStatic.variance (ν j s):=by
      have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at _ ht)
        (htr n hnN j _ ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
      have hNp : ∀ᵐ x ∂(volume:Measure Plane), 0≤ν j s x:=by
        filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) hd.ne').ae hp.2.1] with x hx
        exact mul_nonneg (by positivity : 0≤d^2/1) hx
      exact integral_nonneg_of_ae (hNp.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
    let E:=(1024/(2*c)^3+Hn s)*(∑ j,CorrectedEnergyStatic.variance (ν j s))
    let e:=fun j=>deriv (centroid (ν j)) s-PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j
    have he (j:Fin 4) : ‖e j‖≤E:=by
      have hh:=(hError.2.2 j).2.2
      rw [hHN,hPoint] at hh
      have hi:=Finset.single_le_sum (fun j _=>hI j) (Finset.mem_univ j)
      have hH : 0≤Hn s:=ENNReal.toReal_nonneg
      change ‖e j‖≤(256*(4:ℝ)/(2*c)^3)*(∑ j,CorrectedEnergyStatic.variance (ν j s))+
        Hn s*CorrectedEnergyStatic.variance (ν j s) at hh
      norm_num only [show (256:ℝ)*4=1024 by norm_num] at hh
      dsimp only [E]
      nlinarith only [hh,mul_le_mul_of_nonneg_left hi hH]
    have hJets (j:Fin 4) : HasDerivAt (centers ν j)
        (PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j+e j) s:=by
      have hh:=(hError.2.2 j).2.1
      apply hh.congr_deriv
      rw [←hh.deriv]
      dsimp only [e,ClusterCorrectedTransport.centers]
      abel
    have hGrad:=HierarchyNormalizedSourceConvexGradient.gradient_bound hq hL hScale hδ hδmax hnN strength hε
      hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht (Z s) (hcarrier s hsC) (hCenters s hsC)
    have hHess:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hnN hMargin strength hε
      hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht (Z s) (hcarrier s hsC) (hCenters s hsC)
    refine ⟨Finset.sum_nonneg (fun j _=>hI j),hHess.2.2.2,?_⟩
    exact ArcSourceDefectAlgebra.defect_le hcsep hC hGrad.1 ν Vn e hJets (hsep s hsC) (hdiam s hsC)
      hGrad.2.2.1 hGrad.2.2.2.1 (fun x hx=>(hGrad.2.2.2.2.1 x hx).1)
      (fun x hx=>(hGrad.2.2.2.2.1 x hx).2) he
  have hhpos:=Scales.h_pos L
  have hh8 : Scales.h L≤1/8:=Scales.exp_neg_L_le_one_eighth hL
  have hAG : τ*Scales.h L^Scales.beta q≤(Scales.h L)^2:=by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq,←Real.rpow_natCast (Scales.h L) 2]
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one
        (Scales.L_pos_of_log_eight_le hL).le (Scales.alpha_pos hq).le n)
        (Real.rpow_pos_of_pos hhpos (2:ℝ)).le
  have hA1 : 64*τ*Scales.h L^Scales.beta q≤1:=by nlinarith only [hAG,hh8,hhpos]
  have hK0 : 0≤3/c+2*C+1:=by positivity
  have hh3 : (Scales.h L)^3≤1:=pow_le_one₀ hhpos.le (hh8.trans (by norm_num))
  have hBound (s:ℝ) (hs:s∈Ioo (0:ℝ) S) : Wn s≤3/c+2*C+1:=by
    obtain ⟨hI,hH,hW⟩:=hSharp s hs
    have hH256 : Hn s≤256:=by nlinarith only [hH,hh3]
    have hE : (1024/(2*c)^3+Hn s)*(∑ j,CorrectedEnergyStatic.variance (ν j s))≤1:=by
      calc
        _≤(1024/(2*c)^3+256)*(∑ j,CorrectedEnergyStatic.variance (ν j s)):=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hH256) hI
        _≤(1024/(2*c)^3+256)*(Cvar*(Scales.eta q L n)^2):=
          mul_le_mul_of_nonneg_left (hVar s (Ioo_subset_Icc_self hs)) (by positivity)
        _=Cvar*(1024/(2*c)^3+256)*(Scales.eta q L n)^2:=by ring
        _≤1:=hSmall
    nlinarith only [hW,hE,mul_le_mul_of_nonneg_left hA1 (by positivity : 0≤2*C)]
  have hAE : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Icc 0 S)),Wn s≤3/c+2*C+1:=by
    have hh : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),Wn s≤3/c+2*C+1:=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hBound s hs)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  refine ⟨hWI,fun s hs=>(hSharp s hs).2.2,?_⟩
  intro σ hσ
  have hSub : Icc (0:ℝ) σ⊆Icc 0 S:=Icc_subset_Icc le_rfl hσ.2
  have hWS : IntervalIntegrable Wn volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (hWI.mono_measure (Measure.restrict_mono hSub le_rfl))
  have hIntegral:=intervalIntegral.integral_mono_ae_restrict hσ.1 hWS intervalIntegrable_const
    (hAE.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hIntegral
  refine ⟨hIntegral,?_⟩
  have hEndBound : σ*(3/c+2*C+1)≤Tplus*(3/c+2*C+1):=
    mul_le_mul_of_nonneg_right (hσ.2.trans hST) hK0
  exact (hIntegral.trans hEndBound).trans_lt (by dsimp only [allowance];linarith)

end EulerLean.Patch.HierarchySourceArcDefectC1
