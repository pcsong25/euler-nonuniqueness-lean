import EulerLean.Patch.HierarchySourceArcContinuationC1
import EulerLean.Vortex.SourceArcTransverseCrossing
import EulerLean.Vortex.SourceEntryMatching
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Actual hierarchy continuation through the outgoing section

Source PDF pp.35--36,59--61. The SAME original isolated orbit determines
its actual reference crossing and full horizon FIRST. Arc geometry and
technical concentration constants are chosen next, before EVERY later
lower bound for ONE L. A further scalar forcing threshold gives genuine
crossing tolerances, uniformly before all cutoffs and current histories.

The original canonical-total/tag flow, initial finite partition and actual
inherited-age entry data feed the proved simultaneous arc continuation.
Its improved carrier, variance and tube estimates discharge the actual
centroid error and literal Hessian producers again on the SAME history.
Thus true closed centroid continuity and EVERY interior centered-field
plus error jet are derived before the actual transverse crossing theorem.
No desired path jet, error, integrability or crossing is an incoming oracle.

Actual entry chart coordinates remain honest inputs. The inverse-chart
estimate derives their full entry discrepancy from all four coordinate
errors. The SAME orbit's initial identity fixes one common rotation; a
primary circle representative changes neither that rotation nor orbit.
The time/state error retains the actual entry discrepancy plus the actual
forcing cap. The full physical horizon tin+tau*Tplus<=T and original entry
age tin/tau are retained. Lemma5.7's positive discrepancy crossing and
quiet-coordinate estimates, their shrinking numerical error, and the
simultaneous coarse stage construction remain separate. Physical section
conversion and the exact main theorem are not claimed by this slice.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceArcCrossingC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1 Vortex ConfigurationField
open scoped ENNReal Topology

theorem exists_one_large_L {q a Rout Cinit cGap δ hStar θref : ℝ} (hq : 3≤q)
    (ha : a<0) (hCinit : 1≤Cinit) (hcGap : 0<cGap) (hδ : 0<δ) (hδmax : δ≤1/64)
    (u : ℝ→VortexState) (hu : ∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2=1) (hV : ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU : 0<ActualSaddle.U (u 0).1 (u 0).2) (hC : 0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout : Intrinsic.R (u 0).1 (u 0).2<Rout)
    (hStarBound : |hStar|≤1/16) (hu0 : u 0=Reconstruction.fromSaddle 1 hStar 0 θref) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δarc>0,∃ cstar>0,cstar≤1/8 ∧∃ Cstar≥4,
      (∀ y:Configuration,Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
        (fun z=>centralState (u z).1 (u z).2))≤2*δarc →
        (∀ i j:Fin 4,i≠j →2*cstar≤‖y i-y j‖) ∧∀ i j:Fin 4,‖y i-y j‖≤2*Cstar) ∧
    let r:=cstar/16
    let C0:=HierarchySourceArcDefectC1.allowance cstar Cstar Tplus
    ∃ η₀>0,η₀<1 ∧∃ CArc≥1,∃ Cmatch>0,∃ entryTolerance>0,∃ Ctime>0,∃ Cstate>0,
    ∀ L₀:ℝ,∃ L:ℝ,L₀≤L ∧Real.log 8≤L ∧Real.log 2≤3*Scales.alpha q*L ∧
      Scales.ScaleMarginsAt q L ∧
      (∀ n:ℕ,0<Scales.eta q L n ∧Scales.eta q L n<η₀ ∧Scales.eta q L n<1) ∧
      (∀ n:ℕ,4*(Scales.d q L n*r)<δ*Scales.R L n) ∧
    ∀ {T tin:ℝ} (_hT:0<T) (_hT1:T≤1) (_htin:0≤tin)
      {n N:ℕ} (_hnN:n≤N) (_hEnd:tin+Scales.tau q L n*Tplus≤T)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (_htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane), 0≤μ₀ k j x)
    (_hmass : ∀ k≤N, ∀ j, (∫ x:Plane,μ₀ k j x)=1)
    (_hCS : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (Z : ℝ→Plane) (_hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*Tplus)))
    (_hcarrier : ∀ t∈Icc tin (tin+Scales.tau q L n*Tplus), ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (_hCenters : ∀ t∈Icc tin (tin+Scales.tau q L n*Tplus), ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (b0 : Fin 4→Plane)
    (_hDisk : ∀ i, μ₀ n i =ᵐ[volume] fun x=>DiskDensity.density (Scales.a q L n) (x-b0 i))
    (_hInitial : ∀ i, variance (μ n i tin)+(Scales.d q L n)^2*deficit (Scales.a q L n) (μ n i tin)
      ≤Cinit*(Scales.a q L n)^2)
    (_hInitial24 : ∀ i, (∫ x:Plane,μ n i tin x*‖x-center (μ n i tin)‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hInitialSupport : ∀ i,∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ n i tin))
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n))) →
          μ n i tin x=0)
    (_hSame : ∀ t∈Ioo tin (tin+Scales.tau q L n*Tplus), ∀ k∈(Finset.range (N+1)).erase n,∀ l:Fin 4,
      ∀ᵐ x ∂(volume:Measure Plane),μ k l t x≠0 →∀ j∈Finset.univ.erase l,∀ᵐ y ∂(volume:Measure Plane),
        μ k j t y≠0 →cGap*Scales.d q L k≤‖x-y‖),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
    let Yc:=fun s i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s)
    ∀ Aentry Uentry Ventry θentry:ℝ,∀ ξentry:Plane,
      (Aentry,Uentry,Ventry)∈smallSaddleBox →‖ξentry‖≤1/16 →
      Yc 0=CenteredGeometry.configuration Aentry Uentry Ventry θentry ξentry →
      max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖≤entryTolerance →
    let R:=SourceArcCenteredReference.reference (Circle.exp (θentry-θref)) u
    let ρ:=Scales.SourceArcErrorSmall.errorBound q L cstar Cstar (8*(CArc+Cinit)) n
    let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)
    ‖Yc 0-R 0‖≤Cmatch*max (max |Aentry-1| (max |Uentry-hStar| |Ventry|)) ‖ξentry‖ ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn 0)
      ((volume:Measure ℝ).restrict (Icc 0 Tplus)) ∧
    BddAbove (SourceRotationBudget.instantaneous r ν Vn 0 '' Icc (0:ℝ) Tplus) ∧
    SourceRotationBudget.total Tplus r strength ν Vn 0<C0 ∧
    HierarchySourceArcConcentrationC1.Concentration η r CArc (tin/τ) Tplus ν un ∧
    (∀ s∈Icc (0:ℝ) Tplus,Metric.infDist (Yc s)
      (SourceArcSetGeometry.arcSet Tplus (fun z=>centralState (u z).1 (u z).2))≤δarc/2) ∧
    ∃ sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Yc sout)=Rout ∧
      (∃ g:ℝ,HasDerivAt (fun s=>SourceSectionRadius.radius (Yc s)) g sout ∧0<g) ∧
      (∀ s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Yc s)=Rout →s=sout) ∧
      |sout-Ta|≤Ctime*Δ ∧‖Yc sout-R Ta‖≤Cstate*Δ := by
  obtain ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δ0,hδ0,ρ0,hρ0,Ctime,hCtime,Cstate,hCstate,hCross⟩:=
    SourceArcTransverseCrossing.exists_constants ha u hu hfree hA hV hU hC hRout
  have hTp:0<Tplus:=hTa.trans hTaTp
  obtain ⟨δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,hChoose⟩:=
    HierarchySourceArcContinuationC1.exists_one_large_L hq hTp.le ha hCinit hcGap hδ hδmax u hu hfree
  obtain ⟨Cm,hCm,hMatch⟩:=SourceEntryMatching.exists_matched_distance_bound
  let κ:=3/c^2
  let ex:=Real.exp (κ*Tplus)
  have hex:0<ex:=Real.exp_pos _
  let ein:=min (δa/(4*ex)) (δ0/(2*ex))/Cm
  have hein:0<ein:=by dsimp only [ein];positivity
  let erho:=min ρ0 (δ0/(2*Tplus*ex))
  have herho:0<erho:=by dsimp only [erho];positivity
  refine ⟨Ta,hTa,hRefCross,hRefUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δa,hδa,c,hc,hcmax,Cs,hCs,hGeom,η₀,hη₀,hη01,Ca,hCa,Cm,hCm,ein,hein,
    Ctime,hCtime,Cstate,hCstate,?_⟩
  intro L₀
  obtain ⟨Lr,hLr,_hLr0,hRhoSmall⟩:=Scales.SourceArcErrorSmall.exists_threshold hq hc
    (by linarith only [hCs]) (by positivity : 0≤8*(Ca+Cinit)) herho L₀
  obtain ⟨L,hLower,hL,hScale,hMargins,hEtaAll,hMargin,_hRhoArc,hHistory⟩:=hChoose Lr
  refine ⟨L,hLr.trans hLower,hL,hScale,hMargins,hEtaAll,hMargin,?_⟩
  intro T tin hT hT1 htin n N hnN hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr hInit h1 hTop hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let r:=c/16
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let y:=fun s j=>centers ν j s
  let Yc:=fun s i=>y s i-SourceRigidResidual.mean (y s)
  let ρ:=Scales.SourceArcErrorSmall.errorBound q L c Cs (8*(Ca+Cinit)) n
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hr:0<r:=by dsimp only [r];positivity
  have hh:=Scales.h_pos L
  have hη:0<η:=(hEtaAll n).1
  have hρ:0≤ρ:=by
    have hh:=Scales.h_pos L
    have hCs0:0≤Cs:=by linarith only [hCs]
    have hSum:0≤Ca+Cinit:=by linarith only [hCa,hCinit]
    dsimp only [ρ,Scales.SourceArcErrorSmall.errorBound]
    positivity
  have hρsmall:ρ<erho:=hRhoSmall L hLower n
  intro Ae Ue Ve θe ξe hBox hξ hEntry hError
  let qrot:=Circle.exp (θe-θref)
  let R:=SourceArcCenteredReference.reference qrot u
  let Δ:=(‖Yc 0-R 0‖+Tplus*ρ)*ex
  have hMatchAt:‖Yc 0-R 0‖≤Cm*max (max |Ae-1| (max |Ue-hStar| |Ve|)) ‖ξe‖:=by
    have hEntry':Yc 0=CenteredGeometry.configuration Ae Ue Ve θe ξe:=hEntry
    rw [hEntry']
    exact hMatch Ae Ue Ve hStar θe θref ξe hBox hStarBound hξ u hu0
  have hMatchSmall:‖Yc 0-R 0‖≤min (δa/(4*ex)) (δ0/(2*ex)):=by
    have hE:=mul_le_mul_of_nonneg_left hError hCm.le
    have he:Cm*ein=min (δa/(4*ex)) (δ0/(2*ex)):=by dsimp only [ein];field_simp
    exact hMatchAt.trans (hE.trans_eq he)
  have hEntryArc:‖Yc 0-R 0‖*ex≤δa/4:=by
    have hh:‖Yc 0-R 0‖≤δa/(4*ex):=hMatchSmall.trans (min_le_left _ _)
    have hh':‖Yc 0-R 0‖*(4*ex)≤δa:=(le_div_iff₀ (by positivity : 0<4*ex)).mp hh
    nlinarith only [hh']
  let θarc:=Circle.angleDiff (1:Circle) qrot
  have hθarc:θarc∈Icc (0:ℝ) (2*Real.pi):=
    ⟨Circle.angleDiff_nonneg _ _,(Circle.angleDiff_lt_two_pi _ _).le⟩
  have hqrot:Circle.exp θarc=qrot:=by simpa only [mul_one] using
    (Circle.exp_angleDiff_mul (x:=(1:Circle)) (y:=qrot))
  have hEntryArc':‖Yc 0-SourceArcCenteredReference.reference (Circle.exp θarc) u 0‖*
      Real.exp ((3/c^2)*Tplus)≤δa/4:=by simpa only [hqrot] using hEntryArc
  obtain ⟨hBI,hBdd,hTotal,hCon,hVar,hSmall,hTube,hCompare⟩:=
    hHistory hT hT1 htin hTp.le le_rfl hnN hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop
      hpos hmass hCS hμ Z hZ hcarrier hCenters b0 hDisk hInitial hInitial24 hInitialSupport hSame
      θarc hθarc hEntryArc'
  have hΔ0:0≤Δ:=mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hTp.le hρ)) hex.le
  have hΔ:Δ≤δ0:=by
    have hh:‖Yc 0-R 0‖≤δ0/(2*ex):=hMatchSmall.trans (min_le_right _ _)
    have hh':‖Yc 0-R 0‖*(2*ex)≤δ0:=(le_div_iff₀ (by positivity : 0<2*ex)).mp hh
    have hhρ:ρ≤δ0/(2*Tplus*ex):=(hρsmall.le).trans (min_le_right _ _)
    have hhρ':ρ*(2*Tplus*ex)≤δ0:=(le_div_iff₀ (by positivity : 0<2*Tplus*ex)).mp hhρ
    dsimp only [Δ]
    nlinarith only [hh',hhρ']
  have hClose (s:ℝ) (hs:s∈Icc (0:ℝ) Tplus):‖Yc s-R s‖≤Δ:=by
    have hh:‖Yc s-R s‖≤(‖Yc 0-R 0‖+s*ρ)*Real.exp (κ*s):=by
      simpa only [hqrot,κ,ρ,Scales.SourceArcErrorSmall.errorBound] using (hCompare θarc hθarc s hs).1
    have hκ:0≤κ:=by dsimp only [κ];positivity
    exact hh.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hρ))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hκ)) (Real.exp_pos _).le
      (add_nonneg (norm_nonneg _) (mul_nonneg hTp.le hρ)))
  have hyAC (j:Fin 4):AbsolutelyContinuousOnInterval (fun s=>y s j) 0 Tplus:=
    (SourceNormalizedCentroidC1.source_data hT hd hτ hTp.le htin hEnd hflow hΩtr hΩ1 hΩTop
      (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hCS n hnN j) (hμ n hnN j)).1
  have hMeanAC:AbsolutelyContinuousOnInterval (fun s=>SourceRigidResidual.mean (y s)) 0 Tplus:=by
    convert! ((((hyAC 0).add (hyAC 1)).add (hyAC 2)).add (hyAC 3)).const_smul ((4:ℝ)⁻¹) using 1
    funext s
    simp only [Pi.add_apply,SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
    ring
  have hYC:ContinuousOn Yc (Icc (0:ℝ) Tplus):=continuousOn_pi.mpr
    (fun j=>((hyAC j).sub hMeanAC).continuousOn.mono Icc_subset_uIcc)
  let E:=fun s=>SourceCenteredPointError.remainder (Vn s) (y s)
    (fun j=>deriv (centroid (ν j)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn s j)
  have hActual (s:ℝ) (hs:s∈Ioo (0:ℝ) Tplus):
      HasDerivAt Yc (SourceArcFieldLipschitz.centeredField (Yc s)+E s) s ∧‖E s‖≤ρ:=by
    have hsC:=Ioo_subset_Icc_self hs
    have ht:time tin τ s∈Icc (0:ℝ) T:=⟨add_nonneg htin (mul_nonneg hτ.le hsC.1),
      by dsimp only [time];linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le,hEnd]⟩
    have htStage:time tin τ s∈Icc tin (tin+τ*Tplus):=⟨by dsimp only [time];nlinarith only [hτ,hsC.1],
      by dsimp only [time];linarith only [mul_le_mul_of_nonneg_left hsC.2 hτ.le]⟩
    have hGeo:=hGeom (Yc s) ((hTube s hsC).trans (by linarith only [hδa]))
    have hDiff (i j:Fin 4):Yc s i-Yc s j=y s i-y s j:=by
      dsimp only [Yc];rw [sub_sub_sub_comm,sub_self,sub_zero]
    have hSep (i j:Fin 4) (hji:j≠i):2*c≤‖centers ν i s-centers ν j s‖:=by
      have hh:=hGeo.1 i j (Ne.symm hji);rwa [hDiff] at hh
    have hDiam (i j:Fin 4):‖y s i-y s j‖≤2*Cs:=by
      have hh:=hGeo.2 i j;rwa [hDiff] at hh
    have hSupp (j:Fin 4):∀ᵐ x ∂(volume:Measure Plane),x∉Metric.ball (centers ν j s) r →ν j s x=0:=by
      filter_upwards [(hCon.1 s hsC j).2.2.2.2.2.2.1] with x hx
      intro hout
      apply hx
      intro hin
      exact hout (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hin).trans_lt
        ((hSmall s hsC).trans (half_lt_self hr))))
    have hCentered:=HierarchyCenteredCentroidErrorC1.centered_error hT hq hL hScale hδ hδmax hnN hTp.le
      htin hEnd hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ s hs
      (Z (time tin τ s)) (hcarrier _ htStage) (hCenters _ htStage) r (2*c) hr (by positivity)
      (by dsimp only [r];linarith only [hc]) (hMargin n) hSupp hSep (2*Cs)
      (by linarith only [hCs]) hDiam
    have hε (j:Fin 4):|strength j|=1:=by fin_cases j <;> norm_num [strength]
    have hH:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hnN (hMargin n) strength hε
      hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s ht (Z (time tin τ s))
      (hcarrier _ htStage) (hCenters _ htStage)
    have hVar0:0≤∑ j,variance (ν j s):=Finset.sum_nonneg (fun j _=>(hCon.1 s hsC j).1)
    have hVsum:(∑ j,variance (ν j s))≤8*(Ca+Cinit)*η^2:=by
      nlinarith only [hVar s hsC,hCa,hCinit,sq_nonneg η]
    have hCoeff:(1024/(2*c)^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
        (∑ j,variance (ν j s))≤(1024/(2*c)^3+256*(Scales.h L)^3)*(8*(Ca+Cinit)*η^2):=
      mul_le_mul (add_le_add le_rfl hH.2.2.2) hVsum hVar0 (by positivity)
    refine ⟨hCentered.2.2.1,?_⟩
    have hRate:=hCentered.2.2.2
    change ‖E s‖≤_ at hRate
    dsimp only [ρ,Scales.SourceArcErrorSmall.errorBound]
    nlinarith only [hRate,hCoeff]
  have hE (s:ℝ) (hs:s∈Ioo (0:ℝ) Tplus):‖E s‖≤ρ0:=
    (hActual s hs).2.trans ((hρsmall.le).trans (min_le_left _ _))
  obtain ⟨sout,hsout,hRoot,hRootJet,hRootPos,hUnique,hTime,hState⟩:=
    hCross qrot Yc E Δ hΔ0 hΔ hYC (fun s hs=>(hActual s hs).1) hE hClose
  exact ⟨hMatchAt,hBI,hBdd,hTotal,hCon,hTube,sout,hsout,hRoot,
    ⟨_,hRootJet,hRootPos⟩,hUnique,hTime,hState⟩

end EulerLean.Patch.HierarchySourceArcCrossingC1
