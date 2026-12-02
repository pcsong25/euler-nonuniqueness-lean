import EulerLean.Patch.NonselfC0TagAuxiliaryFlow
import EulerLean.Patch.FixedInitialTubeGeometryC0
import EulerLean.Patch.PrescribedExteriorC0LocalTagGraph
import EulerLean.Patch.RadialCoreFieldC0Regularity
import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Patch.WienerExteriorMatchingC0

/-!
# The original finite-hierarchy disk tag is an actual local analytic graph

The original canonical RLF, initial finite partition and honest stopped
geometry construct ONE common compact matching stream before selecting
any candidate. Initial disk integrability and transport derive the actual
initial centroid and positivity. A compact initial spatial slice gives a
positive fixed cylinder; actual spatial-Jacobian matching and original
nonself curl zero derive harmonicity there, while compact spatial data
derive a finite gradient bound. No stream or local field certificate is
an input.

The fixed-stream candidate producer identifies the ORIGINAL tag at every
closed physical time, retaining the actual epsilon_i*Gamma_n, eta-squared
clock, unsigned/signed transports and candidate maps. The selected center
is the actual original probability centroid. Genuine weighted mean
integrability then transfers its derivative to the ORIGINAL nonself field,
including every remote tag and all three companions. Source PDF pp.82--87.
The stopped regime and source-uniform quantitative continuation are separate.
-/

noncomputable section
namespace EulerLean.Patch.NonselfC0InitialDiskGraph
open Set Filter MeasureTheory Euler TransportMoment WeightedWienerSpace WienerProjections
open scoped ENNReal Topology
local notation "E" => Space ℤ

private theorem initial_centroid {T η:ℝ} (hT:0≤T) (hη:0<η)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htr:Flow.ExactTransportOn T μ μ₀ X)
    {b:Plane} (hDisk:μ₀=ᵐ[volume] fun x=>DiskDensity.density η (x-b)):
    Integrable (fun x:Plane=>μ₀ x • x) volume ∧ centroid μ 0=b := by
  have hRows:(fun x:Plane=>μ₀ x • x)=ᵐ[volume]
      fun x=>InitialClusterEnergy.translatedDensity η b x • x:=
    hDisk.mono (fun x hx=>congrArg (fun z:ℝ=>z • x) hx)
  have hI:Integrable (fun x:Plane=>μ₀ x • x) volume:=
    (InitialClusterEnergy.integrable_weighted_translated η b continuous_id).congr hRows.symm
  refine ⟨hI,?_⟩
  exact (IntervalCentroidTransport.centroid_initial hT hflow htr).trans
    ((integral_congr_ae hRows).trans (InitialClusterEnergy.center_translatedDensity hη b))

private theorem original_center_rate {ρ η Tc T R:ℝ} (hρ:0≤ρ) (hη:0<η)
    (hTime:η^2*Tc≤T) (h2R:2*η≤R) {g:ℝ→E} {c:ℝ→Plane} {μ:ℝ→Plane→ℝ}
    {Pe:ℝ×Plane→ℝ} {V:ℝ→Plane→Plane}
    (hPe:∀s∈Icc (0:ℝ) Tc,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (η^2*s,x)))
    (hSmall:∀s∈Icc (0:ℝ) Tc,‖g s‖≤1/64)
    (hCenter:∀s∈Icc (0:ℝ) Tc,centroid μ (η^2*s)=c s)
    (hMatch:∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (centroid μ t) R,
      StreamTestDerivatives.streamTest Pe (t,x)=V t x)
    (hCD:∀s∈Ioo (0:ℝ) Tc,HasDerivAt c (η • WienerCoreIntervalField.mean hρ η Pe g c s) s):
    ∀s∈Ioo (0:ℝ) Tc,HasDerivAt c
      (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
        (WienerAreaChartGeometry.radialCoefficients hρ (g s))) s := by
  intro s hs
  have hsC:s∈Icc (0:ℝ) Tc:=Ioo_subset_Icc_self hs
  have ht:η^2*s∈Icc (0:ℝ) T:=
    ⟨mul_nonneg (sq_nonneg η) hsC.1,(mul_le_mul_of_nonneg_left hsC.2 (sq_nonneg η)).trans hTime⟩
  have he (x:Plane) (hx:x∈Metric.closedBall (c s) (2*η)):
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x:=by
    apply hMatch (η^2*s) ht x
    rw [hCenter s hsC]
    exact (Metric.closedBall_subset_closedBall h2R) hx
  have hm:RadialExteriorOperator.mean η (V (η^2*s)) (c s)
      (WienerAreaChartGeometry.radialCoefficients hρ (g s))=
      WienerCoreIntervalField.mean hρ η Pe g c s:=
    (WienerExteriorMatchingC0.mean_eq hρ hη g c (hSmall s hsC) (hPe s hsC) he).2.2
  rw [hm]
  exact hCD s hs

theorem exists_local_graph {T L δ r s ell R η : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) (hRr : R < r)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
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
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0)
    (hCoreCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ n i) t) R → μ n i t y=0)
    (hε : (ε i)^2=1) (hη : 0<η) (hηsmall : η≤R/16) {b : Plane}
    (hDisk : μ₀ n i =ᵐ[volume] fun x => DiskDensity.density η (x-b)) :
    centroid (μ n i) 0=b ∧
    ∃(Pe:ℝ×Plane→ℝ)(O:Set (ℝ×Plane))(B:Set Plane),
      Continuous Pe ∧ (∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (t,x))) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2) ∧
      HasCompactSupport Pe ∧ IsCompact B ∧ (∀t x,x∉B→Pe (t,x)=0) ∧ IsOpen O ∧
      (∀t∈Icc (0:ℝ) T,∀x∈Metric.closedBall (centroid (μ n i) t) R,(t,x)∈O) ∧
      (∀p∈O,p.1∈Icc (0:ℝ) T→p.2∈Metric.ball (centroid (μ n i) p.1) r) ∧
      (∀p∈O,p.1∈Icc (0:ℝ) T→
        StreamTestDerivatives.streamTest Pe p=
          HierarchyVelocitySplitting.nonself q L N n i ε (fun k j=>μ k j p.1) p.2 ∧
        fderiv ℝ (fun x=>StreamTestDerivatives.streamTest Pe (p.1,x)) p.2=
          fderiv ℝ (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j=>μ k j p.1)) p.2) ∧
    ∃Tc>0,η^2*Tc≤T ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 Tc) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) Tc,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => CircularMultiplier.weight (1/256) 2 m*
          ‖coefficients (CircularMultiplier.weight (1/256) 1) (g t) m‖) ∧ ‖c t-b‖<R/8) ∧
      (∀t∈Ioo (0:ℝ) Tc,HasDerivAt c
        (η • WienerCoreIntervalField.mean (by norm_num : 0≤(1/256:ℝ)) η Pe g c t) t) ∧
      (∀t∈Ioo (0:ℝ) Tc,HasDerivAt c
        (η • RadialExteriorOperator.mean η
          (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j=>μ k j (η^2*t))) (c t)
          (WienerAreaChartGeometry.radialCoefficients (by norm_num : 0≤(1/256:ℝ)) (g t))) t) ∧
      let μA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) 1 η g c
      let ωA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) ((ε i)*(Scales.Gamma q L n)) η g c
      let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
      let XA := IntervalContinuousFlow.forward (η^2*Tc) uA
      let YA := IntervalContinuousFlow.inverse (η^2*Tc) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*Tc) uA XA YA ∧
        Flow.ExactTransportOn (η^2*Tc) μA (fun x => DiskDensity.density η (x-b)) XA ∧
        Flow.ExactTransportOn (η^2*Tc) ωA (fun x => ((ε i)*(Scales.Gamma q L n))*DiskDensity.density η (x-b)) XA ∧
        AEStronglyMeasurable (Function.uncurry μA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*Tc))).prod (volume : Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ωA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*Tc))).prod (volume : Measure Plane)) ∧
        ∀τ∈Icc (0:ℝ) (η^2*Tc),(μ n i) τ=ᵐ[volume]μA τ ∧
          canonicalVelocity ((μ n i) τ)=canonicalVelocity (μA τ) ∧
          Integrable (fun x : Plane => (μ n i) τ x • x) volume ∧
          (∫x : Plane,(μ n i) τ x • x)=c (τ/η^2) := by
  have hb0:centroid (μ n i) 0=b:=
    (initial_centroid hT.le hη hflow (htr n hnN i) hDisk).2
  have hRpos:0<R:=by linarith
  have hrpos:0<r:=hRpos.trans hRr
  have hpos:∀ᵐx∂(volume:Measure Plane),0≤μ₀ n i x:=by
    filter_upwards [hDisk] with x hx
    rw [hx]
    exact DiskDensity.density_nonneg η (x-b)
  obtain ⟨Pe,O,B,Z,Q,hPe,hPs,hDP,hDDP,hPc,hB,hBc,hO,hTube,hInside,hMatch,
      hActive,hAux,hUnsigned,hSigned,hAgreement⟩:=
    NonselfC0TagAuxiliaryFlow.exists_auxiliary hT hL hδ hδmax hmargin q N n hnN i ε hr hrpos hRr
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hc hpos hμ hlocal hsep hcarrier hCompCarrier hCoreCarrier
  have hZero (x:Plane) (hx:x∈Metric.closedBall b R):((0:ℝ),x)∈O:=by
    apply hTube 0 ⟨le_rfl,hT.le⟩ x
    simpa only [hb0] using hx
  obtain ⟨τ,hτ,hτT,hCylinder⟩:=FixedInitialTubeGeometryC0.exists_cylinder hT hRpos hO hZero
  have hRegions:=FixedInitialTubeGeometryC0.local_balls hRpos b
  have hDC:=NonselfClosedDivCurl.differentiable_div_curl hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr (fun k hk j=>memLp_one_iff_integrable.mp (h1 k hk j))
    hc hμ hlocal hsep hcarrier hCompCarrier
  have hCurl (t:ℝ) (ht:t∈Icc (0:ℝ) τ) (x:Plane) (hx:x∈Metric.ball b (R/2)):
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x)=0:=by
    have htT:t∈Icc (0:ℝ) T:=⟨ht.1,ht.2.trans hτT⟩
    have hp:(t,x)∈O:=hCylinder t ht x (hRegions.2.2.2 hx)
    have hfd:fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x=
        fderiv ℝ (HierarchyVelocitySplitting.nonself q L N n i ε (fun k j=>μ k j t)) x:=
      (hMatch (t,x) hp htT).2
    exact (congrArg PlanarConvection.curlMap hfd).trans
      (hDC t htT x (Metric.ball_subset_closedBall (hInside (t,x) hp htT))).2.2
  obtain ⟨_,_,U,hU,A,hA,hBound,hGradient,hLip⟩:=RadialCoreFieldC0Regularity.field_data
    (T:=T) hB (fun t _ x hx=>hBc t x hx) (fun t _=>hPs t) hDP.continuousOn hDDP.continuousOn
  have hGrad (t:ℝ) (ht:t∈Icc (0:ℝ) τ) (x:Plane) (_hx:x∈Metric.ball b (R/2)):
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A:=
    hGradient t ⟨ht.1,ht.2.trans hτT⟩ x
  have hTrDisk:Flow.ExactTransportOn T (μ n i) (fun x=>DiskDensity.density η (x-b)) X:=by
    intro t ht
    filter_upwards [htr n hnN i t ht,hDisk] with x hx hd
    exact hx.trans hd
  have hMeasure:(((volume:Measure ℝ).restrict (Icc 0 τ)).prod (volume:Measure Plane))≤
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hτT) le_rfl) le_rfl
  have hField:=hActive.filter_mono (ae_mono hMeasure)
  have hGraph:=PrescribedExteriorC0LocalTagGraph.exists_local_graph hτ hε (Scales.Gamma_pos q L n) hη
    (hflow.restrict hτ.le hτT) (hTrDisk.restrict hτT) ((hμ n hnN i).mono_measure hMeasure).aemeasurable
    hB (fun t _ x hx=>hBc t x hx) (fun t _=>hPs t) hDP.continuousOn hDDP.continuousOn hField
    (Metric.isOpen_ball) (convex_ball b (R/2)) hCurl hRegions.1 hRegions.2.1 hA hRegions.2.2.1 hGrad
    (by linarith:η≤(R/4)/4)
  obtain ⟨Tc,hTc,hTcτ,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hCD,hFlowA,hTrA,hTrSigned,hμA,hωA,hEq⟩:=hGraph
  have hTime:η^2*Tc≤T:=hTcτ.trans hτT
  have hCenter (t:ℝ) (ht:t∈Icc (0:ℝ) Tc):centroid (μ n i) (η^2*t)=c t:=by
    have hp:η^2*t∈Icc (0:ℝ) (η^2*Tc):=
      ⟨mul_nonneg (sq_nonneg η) ht.1,mul_le_mul_of_nonneg_left ht.2 (sq_nonneg η)⟩
    simpa only [centroid,mul_div_cancel_left₀ t (pow_ne_zero 2 hη.ne')] using (hEq (η^2*t) hp).2.2.2
  have hOriginal:=original_center_rate (by norm_num:0≤(1/256:ℝ)) hη hTime (by linarith:2*η≤R)
    (fun t _=>hPs (η^2*t)) (fun t ht=>(hGood t ht).2.2.1.trans (by norm_num)) hCenter
    (fun t ht x hx=>(hMatch (t,x) (hTube t ht x hx) ht).1) hCD
  exact ⟨hb0,Pe,O,B,hPe,hPs,hDP,hDDP,hPc,hB,hBc,hO,hTube,hInside,hMatch,
    Tc,hTc,hTime,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hCD,hOriginal,hFlowA,hTrA,hTrSigned,hμA,hωA,hEq⟩

end EulerLean.Patch.NonselfC0InitialDiskGraph
