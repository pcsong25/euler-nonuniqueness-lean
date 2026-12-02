import EulerLean.Patch.BootstrapCoarserParameterFlow
import EulerLean.Patch.OriginalFamilyParameterCompatibility

/-! The continuous lift retained by the stopped comparison gives the physical
chart jet. Covering-map uniqueness identifies it with the phase obtained by
transporting the original disks on the entire closed prefix. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapRetainedParameters
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport
open CorrectedEnergyStatic FullChartSmooth SourceOffsetProjection Reconstruction Scales
open HierarchyQuietSelectedLowerCoordinateC1 HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

def parameterVelocity (q L:ℝ) (N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (t:ℝ):FullChartSmooth.Parameters:=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ j)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun z i=>centers ν i z
  let γ:=fun z=>CenteredChart.axesCLM (y z)
  let v:=fun i=>centroidRate (ν i) un u
  let m:=Vortex.centroid (y u 0) (y u 1) (y u 2) (y u 3)
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hl:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L j strength μ) u m
  let Hu:=HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L N j strength μ) u m
  ((fderiv ℝ SourceShapeProjection.shapeMap (γ u)) (CenteredChart.axesCLM v),
    ((((deriv (fun z=>(γ z).1.1) u/(γ u).1.1).im+
      (deriv (fun z=>(γ z).1.2) u/(γ u).1.2).im)/2),
      SourceOffsetProjection.projected (fun i=>y u i-m) Hl+
        SourceOffsetProjection.projected (fun i=>y u i-m) Hu+SourceOffsetProjection.Loff e))

private theorem same_angle {A U V θ ψ : ℝ} (hA : 0<A)
    (he : fromSaddle A U V θ=fromSaddle A U V ψ) : Circle.exp θ=Circle.exp ψ := by
  have hθ := FullChartSmooth.fromSaddle_orientation_shift A U V 0 θ
  have hψ := FullChartSmooth.fromSaddle_orientation_shift A U V 0 ψ
  rw [zero_add] at hθ hψ
  have hz : (fromSaddle A U V 0).1 ≠ 0 := by
    apply norm_pos_iff.mp
    change 0<‖positive A _ _ 0‖
    rw [positive_norm]
    exact positiveRadius_pos _ _ hA
  apply Subtype.ext
  simpa only [Circle.coe_exp,phase,mul_comm Complex.I] using
    mul_right_cancel₀ hz (congrArg Prod.fst ((hθ.symm.trans he).trans hψ))

private theorem parameters_ac {q L T : ℝ} {μ : ℕ→Fin 4→ℝ→Plane→ℝ} {j : ℕ} {φ : ℝ→ℝ}
    (hT : 0≤T) (hγ : AbsolutelyContinuousOnInterval (axes q L j μ) 0 T)
    (hφ : AbsolutelyContinuousOnInterval φ 0 T)
    (hbox : ∀ t∈Icc (0:ℝ) T, axes q L j μ t∈SourceQuietChartClosure.sourceBox) :
    AbsolutelyContinuousOnInterval (actualParameters q L μ j φ) 0 T := by
  let γ := axes q L j μ
  have hU : ∀ t∈uIcc (0:ℝ) T, γ t∈SourceQuietChartClosure.sourceBox := by
    simpa only [uIcc_of_le hT] using hbox
  obtain ⟨θ,hchart⟩ := SourceQuietChartPaths.exists_phase γ (uIcc (0:ℝ) T) hU
  have hAUV := SourceShapePathRegularity.coordinates_ac hγ
    (fun t=>Intrinsic.A (γ t).1.1 (γ t).1.2) (fun t=>ContinuousUnstableObservable.value (γ t).1)
    (fun t=>CanonicalQuietStopMonitorsC1.stableValue (γ t).1) θ (fun t=>(γ t).2)
    (fun t ht=>(hchart t ht).1) (fun t ht=>(hchart t ht).2.1)
    (fun t ht=>(hchart t ht).2.2.1) (fun t ht=>(hchart t ht).2.2.2.2)
  have hu := TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.1
    (fun t ht=>(SourceQuietChartPaths.coordinates (hU t ht)).1)
  have hv := TransportMoment.absolutelyContinuousOnInterval_congr hAUV.2.2
    (fun t ht=>(SourceQuietChartPaths.coordinates (hU t ht)).2.1)
  have hχ := Euler.absolutelyContinuousOnInterval_comp_lipschitz hγ
    (ContinuousLinearMap.snd ℝ (Plane×Plane) Plane).lipschitz
  exact Euler.absolutelyContinuousOnInterval_prodMk
    (Euler.absolutelyContinuousOnInterval_prodMk hAUV.1 (Euler.absolutelyContinuousOnInterval_prodMk hu hv))
    (Euler.absolutelyContinuousOnInterval_prodMk hφ hχ)

theorem retained_lift {q L δ T Cphase Cres : ℝ} {j N : ℕ} {φ : ℝ→ℝ}
    {Ω : ℝ→Plane→ℝ} {μ : ℕ→Fin 4→ℝ→Plane→ℝ} (hT : 0≤T)
    (hFull : HierarchySourceFullParameterJetC1.FullParameterJetData q L δ 0 (T/tau q L j)
      Cphase Cres j N Ω μ)
    (hφc : ContinuousOn φ (Icc (0:ℝ) T))
    (hφ0 : φ 0=Complex.arg (axes q L j μ 0).1.1-SourceCommonPhasePaths.relativePhase (axes q L j μ 0).1/2)
    (hφrec : ∀t∈Icc (0:ℝ) T, axes q L j μ t = inverseTuple (actualParameters q L μ j φ t))
    (hbox : ∀t∈Icc (0:ℝ) T, axes q L j μ t∈SourceQuietChartClosure.sourceBox) :
    AbsolutelyContinuousOnInterval (actualParameters q L μ j φ) 0 T ∧
    ∀t∈Ioo (0:ℝ) T, HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 (t/tau q L j) j N Ω μ ∧
      ∀ tin τobs s : ℝ, time tin τobs s=t →
        HasDerivAt (fun u=>actualParameters q L μ j φ (time tin τobs u))
          ((τobs/tau q L j) • parameterVelocity q L N Ω μ j t) s := by
  let τ := tau q L j
  have hτ : 0<τ := tau_pos q L j
  have hEnd : 0+tau q L j*(T/tau q L j)=T := by rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  dsimp only [HierarchySourceFullParameterJetC1.FullParameterJetData] at hFull
  obtain ⟨_,hγ,_,ψ,hψAC,hψC,hψ0,_,_,_,_,_,_,_,_,hInv,_,_,hJets⟩ := hFull
  rw [hEnd] at hγ hψAC hψC
  have ht' (t : ℝ) : time 0 τ (t/τ)=t := by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hphysical (t : ℝ) : time 0 (tau q L j) (t/(tau q L j))=t := ht' t
  have heq : EqOn φ ψ (Icc (0:ℝ) T) := by
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc hφc hψC ?_
      (a:=0) ⟨le_rfl,hT⟩ (hφ0.trans hψ0.symm)
    intro t ht
    have hs : t/τ ∈ Icc (-(0/τ)) (T/τ) := by
      simpa only [zero_div,neg_zero,mem_Icc] using And.intro
        (div_nonneg ht.1 hτ.le) ((div_le_div_iff_of_pos_right hτ).mpr ht.2)
    have hψrec : axes q L j μ t=inverseTuple (actualParameters q L μ j ψ t) := by
      simpa only [τ,axes,actualParameters,ClusterCorrectedTransport.centers,SourceNormalizationExteriorC1.components,
        TransportMoment.centroid,CorrectedEnergyStatic.center,hphysical] using hInv (t/τ) hs
    have hA := (SourceQuietChartPaths.coordinates (hbox t ht)).2.2.1
    have hApos : 0<Intrinsic.A (axes q L j μ t).1.1 (axes q L j μ t).1.2 := by
      linarith only [(abs_le.mp hA).1]
    exact same_angle hApos
      (congrArg Prod.fst ((hφrec t ht).symm.trans hψrec))
  have hφAC : AbsolutelyContinuousOnInterval φ 0 T :=
    TransportMoment.absolutelyContinuousOnInterval_congr hψAC
      (fun t ht=>(heq (by simpa only [uIcc_of_le hT] using ht)).symm)
  refine ⟨parameters_ac hT hγ hφAC hbox,?_⟩
  intro t ht
  have hs : t/τ∈Ioo (-(0/τ)) (T/τ) := by
    simpa only [zero_div,neg_zero,mem_Ioo] using And.intro
      (div_pos ht.1 hτ) ((div_lt_div_iff_of_pos_right hτ).mpr ht.2)
  have hj := hJets (t/τ) hs
  refine ⟨hj.1,?_⟩
  intro tin τobs s hend
  have hobs := hj.2.2.2 tin τobs s (hend.trans (ht' t).symm)
  change HasDerivAt (fun z=>actualParameters q L μ j ψ (time 0 τ ((time tin τobs z-0)/τ)))
    ((τobs/τ) • parameterVelocity q L N Ω μ j t) s at hobs
  simp only [sub_zero,ht'] at hobs
  apply hobs.congr_of_eventuallyEq
  have htend : Tendsto (time tin τobs) (𝓝 s) (𝓝 t) := by
    rw [←hend]
    exact (show Continuous (time tin τobs) by unfold time; fun_prop).continuousAt
  filter_upwards [htend (Ioo_mem_nhds ht.1 ht.2)] with z hz
  unfold actualParameters
  rw [heq (Ioo_subset_Icc_self hz)]

end EulerLean.Patch.BootstrapRetainedParameters
