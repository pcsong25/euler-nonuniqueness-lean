import EulerLean.Patch.BootstrapFiniteMaterial
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import EulerLean.Patch.IntervalLogTransport
import EulerLean.Patch.SourceLogEnergyScaling
import EulerLean.Euler.FiniteDiskEulerContinuity
import EulerLean.Foundation.MovingL1CarrierIntegral

/-! Genuine closed continuity of native patch monitors, before any
provisional geometric or concentration estimate is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNativePatchContinuity
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial CanonicalSpatialRescaling
open scoped ENNReal Topology

/-- Singular self-energy is AC on the ORIGINAL physical unit interval;
the fixed spatial dilation retains its actual logarithmic shift. -/
theorem deficit_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (fun t=>deficit (eta q L n) (density (d q L n) 1 (tags h mode n i t))) (Icc (0:ℝ) 1):=by
  let Ω:=(h.evolution mode).vorticity
  let μ:=canonicalTags h mode n i
  let μ₀:=initial h mode n i
  have one:=on_unit h h3 mode
  have hp:=disk_properties h mode n i
  obtain ⟨hu,U,hU,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=
    TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) zero_le_one (fun _=>(1:ℝ))
      (μ:=fun _=>Ω) (μ₀:=fun _=>SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode))
      one.1 (fun _=>one.2.1) (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
      (fun _=>OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
  have he:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _:Unit=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu hspeed
  have huMeas:AEStronglyMeasurable (Function.uncurry (fun t=>canonicalVelocity (Ω t)))
      (((volume:Measure ℝ).restrict (Icc (0:ℝ) 1)).prod (volume:Measure Plane)):=by
    simpa only [Function.uncurry_def,←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ:=(volume:Measure ℝ).prod (volume:Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hTr:Flow.ExactTransportOn 1 μ μ₀ (CanonicalRegularFlow.forward Ω):=(one.2.2 n i).1
  have hEnergy:=IntervalLogTransport.selfEnergy_transport zero_lt_one one.1 hTr
    (hp.1 1) (hp.1 ⊤) hp.2.2.2 huMeas hU hspeed
  have hEnergyC:ContinuousOn (fun t=>LogEnergyIntegrability.selfEnergy (μ t)) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using hEnergy.2.1.continuousOn
  obtain ⟨R,hR,hAll⟩:=IntervalLogTransport.memLp_support_mass zero_lt_one one.1 hTr
    (hp.1 1) (hp.1 ⊤) hp.2.2.2 hU hspeed
  have hc:ContinuousOn (fun t=>LogEnergyIntegrability.selfEnergy (DiskDensity.density (eta q L n))-
      (LogEnergyIntegrability.selfEnergy (μ t)+Real.log (d q L n))) (Icc (0:ℝ) 1):=
    continuousOn_const.sub (hEnergyC.add continuousOn_const)
  apply hc.congr
  intro t ht
  dsimp only
  have hDil:=SourceLogEnergyScaling.selfEnergy_dilation (d_pos q L n)
    (hAll t ht).1 (hAll t ht).2.1 (hAll t ht).2.2.1
  have hMass:(∫x:Plane,μ t x)=1:=(hAll t ht).2.2.2.trans hp.2.2.1
  have heq:μ t=ᵐ[volume]tags h mode n i t:=(one.2.2 n i).2.2 t ht
  have hD:density (d q L n) 1 (μ t)=ᵐ[volume]density (d q L n) 1 (tags h mode n i t):=by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume:Measure Plane) (d_pos q L n).ne').ae_eq heq] with x hx
    exact congrArg (fun w:ℝ=>(d q L n)^2/1*w) hx
  rw [←(VarianceConcentration.variance_deficit_congr hD (eta q L n)).2,
    deficit,hDil.2.2,hMass]
  norm_num

/-- All centered polynomial moments of each actual tagged disk are
continuous on the closed physical unit interval. Genuine raw L1 of the
weighted density is obtained before its integral continuity. -/
theorem central_moment_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (k:ℕ):
    (∀t∈Icc (0:ℝ) 1,Integrable (fun x:Plane=>tags h mode n i t x*‖x-center (tags h mode n i t)‖^k) volume) ∧
    ContinuousOn (fun t=>∫x:Plane,tags h mode n i t x*‖x-center (tags h mode n i t)‖^k) (Icc (0:ℝ) 1):=by
  let μ:=tags h mode n i
  let e:=h.evolution mode
  have h1:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hpath:=BoundedMaterialTagContinuity.strongLp_tag h3 e h1 hTop (tag_transport h mode n i)
    le_rfl (by simp) (TranslatedDiskLp.memLp (a q L n) (h.initialCenters mode n i) 1)
  let D:=(eLpNorm (SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)) 1 volume).toReal+
    (eLpNorm (SignedHierarchyData.finiteDatum q L (N+1) (h.initialCenters mode)) ⊤ volume).toReal
  have hs:=TaggedMomentContinuity.disk_tag_carrier h3 e h1 hTop
    (le_refl D) (le_refl ‖h.initialCenters mode n i‖) (tag_transport h mode n i)
  have hb:Continuous (fun t:Icc (0:ℝ) 1=>center (μ t)):=
    FiniteDiskEulerContinuity.continuous_tag_moment h3 e h1 hTop (tag_transport h mode n i) continuous_id
  have hw:=MovingL1CarrierIntegral.continuous_weighted
    (isCompact_closedBall (0:Plane) (‖h.initialCenters mode n i‖+a q L n+(2*Real.pi+1)*D))
    (fun t:Icc (0:ℝ) 1=>μ t) (fun t=>hpath.memLp t t.2) hpath.continuous
    (fun t=>hs t t.2) (fun t (x:Plane)=>‖x-center (μ t)‖^k)
    ((continuous_snd.sub (hb.comp continuous_fst)).norm.pow k)
  refine ⟨fun t ht=>by simpa only [smul_eq_mul] using hw.1 ⟨t,ht⟩,?_⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hw.2.congr
  intro t
  change (∫x:Plane,μ t x • ‖x-center (μ t)‖^k)=_
  simp only [smul_eq_mul]
  rfl

/-- The actual essential-support radius is the maximum of the genuine
continuous disk-image distances; no prescribed support bound is used. -/
theorem support_radius_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (fun t=>BootstrapPatchQuantity.supportRadius (tags h mode n i t)) (Icc (0:ℝ) 1):=by
  let e:=h.evolution mode
  let K:=Metric.closedBall (h.initialCenters mode n i) (a q L n)
  have h1:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hv:StrongLpPath e.vorticity 3 (by norm_num) volume:=by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one (by norm_num:(1:ℝ)<3) h3 e.vorticity_lp
  have hn:=EvolutionCanonicalFlow.norm_bounds e h1 hTop
  have hF:=(continuous_canonical_forward_inverse e.vorticity_l1 hv
    (fun t ht=>(hn t ht).1) (fun t ht=>(hn t ht).2.le)).1
  have hb:Continuous (fun t:Icc (0:ℝ) 1=>center (tags h mode n i t)):=
    FiniteDiskEulerContinuity.continuous_tag_moment h3 e h1 hTop (tag_transport h mode n i) continuous_id
  let :CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf:Continuous (fun p:Icc (0:ℝ) 1×K=>
      ‖CanonicalRegularFlow.forward e.vorticity p.1 p.2-center (tags h mode n i p.1)‖):=
    ((hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
      (hb.comp continuous_fst)).norm
  have hm:Continuous (fun t:Icc (0:ℝ) 1=>sSup ((fun y:K=>
      ‖CanonicalRegularFlow.forward e.vorticity t y-center (tags h mode n i t)‖) '' univ)):=
    (isCompact_univ:IsCompact (Set.univ:Set K)).continuous_sSup hf
  have heq (t:Icc (0:ℝ) 1):BootstrapPatchQuantity.supportRadius (tags h mode n i t)=
      sSup ((fun y:K=>‖CanonicalRegularFlow.forward e.vorticity t y-center (tags h mode n i t)‖) '' univ):=by
    rw [BootstrapPatchQuantity.supportRadius,disk_image h h3 mode n i t.property]
    congr 1
    ext z
    simp only [Set.mem_image,Set.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,y.property,rfl⟩,rfl⟩
  exact continuousOn_iff_continuous_domRestrict.mpr (hm.congr (fun t=>(heq t).symm))

/-- The literal four-term quantity of Definition4.1 is continuous before
any stopped guard. It retains physical t/tau in BOTH age denominators. -/
theorem quantity_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (fun t=>BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)) (Icc (0:ℝ) 1):=by
  let dₙ:=d q L n
  let η:=eta q L n
  let τ:=tau q L n
  have hd:0<dₙ:=d_pos q L n
  have hη:0<η:=eta_pos q L n
  have hτ:0<τ:=tau_pos q L n
  have hV:ContinuousOn (fun t=>variance (tags h mode n i t)) (Icc (0:ℝ) 1):=
    (central_moment_continuous h h3 mode n i 2).2
  have hM:ContinuousOn (fun t=>BootstrapPatchQuantity.moment24 (tags h mode n i t)) (Icc (0:ℝ) 1):=
    (central_moment_continuous h h3 mode n i 24).2
  have hAge:ContinuousOn (fun t:ℝ=>1+t/τ) (Icc (0:ℝ) 1):=by fun_prop
  have hAgePos (t:ℝ) (ht:t∈Icc (0:ℝ) 1):0<1+t/τ:=by
    have hh:=div_nonneg ht.1 hτ.le
    linarith only [hh]
  have hDen:ContinuousOn (fun t:ℝ=>dₙ^24*(η*(1+t/τ))^8) (Icc (0:ℝ) 1):=
    continuousOn_const.mul ((continuousOn_const.mul hAge).pow 8)
  have hDenNe (t:ℝ) (ht:t∈Icc (0:ℝ) 1):dₙ^24*(η*(1+t/τ))^8≠0:=
    (mul_pos (pow_pos hd _) (pow_pos (mul_pos hη (hAgePos t ht)) _)).ne'
  have hRad:ContinuousOn (fun t:ℝ=>dₙ*SupportScale.polynomialRadius η (t/τ)) (Icc (0:ℝ) 1):=by
    unfold SupportScale.polynomialRadius
    exact continuousOn_const.mul (continuousOn_const.mul (hAge.rpow_const (fun _ _=>Or.inr (by norm_num))))
  have hRadNe (t:ℝ) (ht:t∈Icc (0:ℝ) 1):dₙ*SupportScale.polynomialRadius η (t/τ)≠0:=
    (mul_pos hd (mul_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos (hAgePos t ht) _))).ne'
  exact (hV.div_const _).sup (((deficit_continuous h h3 mode n i).div_const _).sup
    ((hM.div hDen hDenNe).sup ((support_radius_continuous h h3 mode n i).div hRad hRadNe)))

end EulerLean.Patch.BootstrapNativePatchContinuity
