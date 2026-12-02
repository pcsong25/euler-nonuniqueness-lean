import EulerLean.Patch.ActualMeasuredScatteringDirection
import EulerLean.Patch.OriginalMeasuredDirectionPayment

/-! Source (5.27) with arbitrary accuracy, for the actual measured
isolated direction of the original four centroids. All price and arc
tolerances are selected before the scale and cutoff. The full physical
history and the actual section chart remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceReceiverAsymptoticDirection
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField
open SourceNormalizationJetsC1 OriginalMeasuredDirection OriginalOrdinaryArcStages
open CorrectedEnergyStatic ClusterCorrectedTransport RotationNormalization
open HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedCurrentConcentrationC1
open HierarchySourceCurrentWeightedDefectC1 SourceNormalizationJetsC1
open scoped Topology

private theorem full_phase {q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap
    Rp Cp Cg target T ta α β:ℝ} {N k:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    {uRef u:ℝ→VortexState} {Q:Circle} (he:Circle.exp α=Circle.exp β)
    (h:FullArcData q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap Rp Cp Cg target
      T ta α uRef u Q N k Ω μ) :
    FullArcData q L Tplus Ta b δarc cstar Cgeo CArc Ctime Cstate C K δ rn ap Rp Cp Cg target
      T ta β uRef u Q N k Ω μ := by
  simpa only [FullArcData,sub_zero,he] using h

/-- The outgoing angle is the genuine `ExitMap.exitDirection` of the
actual measured centroids. The absolute elapsed time remains in the
formula, so its fixed O(ζ) contribution is retained without being
misidentified as a vanishing angle error. -/
theorem exists_accuracy {X:Type*} [TopologicalSpace X]
    {q B δ rn C ε η hStar Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      K ap Rp Cpair Cgrowth a C₀ Csched:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<rn) (hrmax:rn≤1/16) (hC:1≤C)
    (hh:hStar∈Icc (-(1:ℝ)/16) (1/16))
    (ha:a<0) (hK:1024≤K) (hTime:0≤Ctime) (hState:0<Cstate) (hSched:0≤Csched) :
    ∀ accuracy>0,∃target>0,target<1/1024 ∧
    ∀ᶠ L:ℝ in atTop,∀(degrees:Finset ℕ),
    QuietNumericalData q L B ε δ rn η (2*C) degrees→
    ∀{N k:ℕ}{hq0:1<q},k+1<N→
    ∀{p:QuietHierarchyEulerParameterFamily.Parameters q L B N}{u:ℝ→VortexState}
    {eQ:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn C N eQ p→
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT→
    HierarchyQuietSelectedTriggeredInitializationC1.LowerMatchingData q L B N p u eQ eT→
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u→
    ∀(ψ ta:X→ℝ) (_hψ:Continuous ψ) (_hta:Continuous ta)
    (_hta0:∀x,0<ta x) (_hta1:∀x,ta x≤1)
    (T phase sout:X→ℝ) (uRef:ℝ→VortexState) (Q:Circle)
    (_hMatch:rotateState Q (u 0)=uRef Ta),
    let n:=k+1
    let τ:=Scales.tau q L n
    let μ:=fun x=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
    let μQ:=QuietHierarchyInitialCarrier.tag eQ p
    let μ0:=fun x=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) (ψ x)
    let F:=fun x=>IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT (ψ x)).vorticity t))
    let Z:=fun x=>TransportedCanonicalReference.reference 1 ((eT (ψ x)).vorticity)
    (∀x,∀t∈Icc (0:ℝ) (ta x),∀j≤N,SourceSupportRadiusContinuity.rawRadius (μ0 x j) (F x)
      (fun _ t=>Z x t+(Scales.R L j:Plane)) t≤δ*Scales.R L j) →
    (∀x,∀t∈Icc (0:ℝ) (ta x),axes q L n (μ x) t∈SourceQuietChartClosure.sourceBox) →
    (∀x,∀t∈Icc (0:ℝ) (ta x),SourceSupportRadiusContinuity.rawRadius (μ0 x n) (F x)
      (ClusterCorrectedTransport.centers (μ x n)) t≤Scales.d q L n*(rn/2)) →
    (∀x,∀t∈Icc (0:ℝ) (ta x),(∑i:Fin 4,CorrectedEnergyStatic.variance (μ x n i t))≤8*C*(Scales.a q L n)^2) →
    (∀x,unstable q L n (μ x) (ta x)-unstable q L n μQ (ta x)=hStar) →
    (∀x,axes q L n (μ x) (ta x)=FullChartSmooth.inverseTuple
      ((action q L n (μ x) (ta x),unstable q L n (μ x) (ta x),stable q L n (μ x) (ta x)),
        (phase x,offset q L n (μ x) (ta x)))) →
    (∀x,OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cpair Cgrowth target (T x) (ta x) (phase x) uRef u Q N k
        (eT (ψ x)).vorticity (μ x)) →
    (∀x,sout x∈Icc (0:ℝ) (Ta+b)) →
    (∀x,OriginalMeasuredSectionContinuity.measuredRadius q L (ta x) n (μ x n) (sout x)=8*K^2) →
    Continuous sout →
    (∀x,SourceNormalizationJetsC1.time (ta x) τ (sout x)≤1) →
    (∀x,SourceNormalizationJetsC1.time (ta x) τ (sout x)≤
      Csched*OriginalSectionSchedule.duration q L n N) →
    ∃θActual:X→ℝ,Continuous θActual ∧ ∀x,
      let ν:=SourceNormalizationExteriorC1.components (ta x) τ (Scales.d q L n) (μ x n)
      let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-
        SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
      (Circle.exp (θActual x):Plane)=ExitMap.exitDirection (Yc (sout x)) ∧
      |θActual x-(-(ta x+τ*sout x)/τ+outgoingConstant Ta hStar Q)|≤accuracy := by
  obtain ⟨Cphase,Cp,hCphase,hCp,hReference⟩:=OriginalMeasuredDirection.exists_on_original_entries (X:=X)
  intro accuracy hAccuracy
  let target:=min ((1:ℝ)/2048) (min (accuracy/144) (Cstate*accuracy/(1+Ctime)))
  have hDen:0<1+Ctime:=by linarith only [hTime]
  have hTarget:0<target:=lt_min (by norm_num) (lt_min (by positivity) (div_pos (mul_pos hState hAccuracy) hDen))
  have hTiny:target<1/1024:=(min_le_left _ _).trans_lt (by norm_num)
  have hAngleTarget:target≤accuracy/144:=(min_le_right _ _).trans (min_le_left _ _)
  have hTimeTarget:Ctime*target≤4*Cstate*(accuracy/4):=by
    calc
      _≤Ctime*(Cstate*accuracy/(1+Ctime)):=mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (min_le_right _ _)) hTime
      _=(Cstate*accuracy)*(Ctime/(1+Ctime)):=by ring
      _≤(Cstate*accuracy)*1:=mul_le_mul_of_nonneg_left ((div_le_one hDen).mpr (by linarith))
        (mul_pos hState hAccuracy).le
      _=4*Cstate*(accuracy/4):=by ring
  refine ⟨target,hTarget,hTiny,?_⟩
  filter_upwards [OriginalMeasuredDirectionPayment.direction_price_on_schedule
    (B:=B) (C:=C) (Csched:=Csched+1) hq hCphase hCp.le (by positivity : 0<accuracy/4),
    OriginalMeasuredDirectionPayment.own_clock_on_schedule hq hSched] with L hPrice hClock
  intro degrees hNum N k hq0 hk p u eQ eT hQuiet hTag hLower hSource ψ ta hψ hta hta0 hta1
    T phase sout uRef Q hMatch
  dsimp only
  intro hMacro hBox hCore hVar hCross hChart hArc hsout hRoot hsoutC hTout1 hSchedule
  have hτ:0<tau q L (k+1):=tau_pos _ _ _
  have hTout0 (x:X):0≤time (ta x) (tau q L (k+1)) (sout x):=
    add_nonneg (hta0 x).le (mul_nonneg hτ.le (hsout x).1)
  obtain ⟨θ,hθ,hJoint,hEnd,hLaw⟩:=hReference hq hδ hδmax hr hrmax hC hh degrees hNum hk
    hQuiet hTag hLower ψ ta hψ hta hta0 hta1 T phase sout uRef u Q
    hMacro hBox hCore hVar hCross hArc hsout hRoot
  let θRef:=fun x=>outgoingAngle (θ x) (ta x/tau q L (k+1)) Q
  let base:=fun x=>θRef x-Complex.arg (Q:Plane)
  have hb:Continuous base:=hEnd.sub continuous_const
  have he (x:X):base x+Complex.arg (Q:Plane)=θRef x:=sub_add_cancel _ _
  have hRot (x:X):Circle.exp (base x)*Q=Circle.exp (θRef x):=by
    rw [←Circle.exp_arg Q,←Circle.exp_add,he x]
  have hSame (x:X):Circle.exp (phase x)=Circle.exp (base x):=by
    apply mul_right_cancel (b:=Q)
    have hc:=SourceQuietChartPaths.coordinates (hBox x (ta x) ⟨(hta0 x).le,le_rfl⟩)
    have hφ:=hChart x
    simp only [action,unstable,stable,offset,hc.1,hc.2.1] at hφ
    exact ((hLaw x).2 (phase x) hφ).symm.trans (hRot x).symm
  have hFull (x:X):FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cpair Cgrowth target (T x) (ta x) (base x) uRef u Q N k
      (eT (ψ x)).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)):=
    full_phase (hSame x) (hArc x)
  obtain ⟨θActual,hCont,hActual⟩:=ActualMeasuredScatteringDirection.on_original_sections
    hq (Nat.le_of_lt hk) p (u 0) hTag ha hK hSource hMatch
    ψ ta base sout T hψ hta hb hsoutC hTout0 hTout1 hFull hTiny hsout hRoot
  refine ⟨θActual,hCont,?_⟩
  intro x
  refine ⟨(hActual x).1,?_⟩
  have hΔ:4*(Cstate*arcError q L Tplus cstar Cgeometry CArc C (ta x) (base x) uRef (k+1)
      (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)))≤target:=by
    obtain ⟨_,_,_,_,_,_,_,hE,_⟩:=(hFull x).2.2
    exact (le_max_right _ _).trans hE
  have hΔsmall:=mul_le_mul_of_nonneg_left hΔ (show 0≤72*Real.pi/4 by positivity)
  have hActualPaid:|θActual x-θRef x|≤accuracy/2:=by
    have hA:=(hActual x).2.1
    rw [he x] at hA
    have hp:72*Real.pi/4≤72:=by linarith only [Real.pi_lt_four]
    have ht:=mul_le_mul_of_nonneg_right hp hTarget.le
    have hs:=mul_le_mul_of_nonneg_left hAngleTarget (by norm_num : (0:ℝ)≤72)
    nlinarith only [hA,hΔsmall,ht,hs]
  have htaTout:ta x≤time (ta x) (tau q L (k+1)) (sout x):=
    le_add_of_nonneg_right (mul_nonneg hτ.le (hsout x).1)
  have hNative:ta x/tau q L (k+1)≤(Csched+1)*(1+ell q L (k+1)):=
    ((div_le_div_iff_of_pos_right hτ).mpr htaTout).trans
      (hClock (k+1) N hk _ (hTout0 x) (hSchedule x))
  have hDirectionPaid:=hPrice (k+1) (ta x) (hta0 x) (hta1 x) hNative
  have hTimePaid:=(OriginalMeasuredDirectionPayment.time_error_at_target hState hTime hTimeTarget
    (hArc x) (hsout x) (hRoot x)).1
  have hReferencePaid:|θRef x-(-(ta x+tau q L (k+1)*sout x)/tau q L (k+1)+
      outgoingConstant Ta hStar Q)|≤accuracy/2:=by
    have hl:=(hLaw x).1
    rw [(hθ x).2.2.1,zero_sub] at hl
    have hp:Cphase*angularPrice q L C (ta x) (k+1)*(ta x/tau q L (k+1))+
        2*Cp*|B| *ReferenceBox.width q L (k+1)+
        Ctime*arcError q L Tplus cstar Cgeometry CArc C (ta x) (phase x) uRef (k+1)
          (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x))≤accuracy/2:=by
      linarith only [hDirectionPaid,hTimePaid]
    simpa only [θRef,neg_div] using hl.trans hp
  exact (abs_sub_le (θActual x) (θRef x) _).trans
    ((add_le_add hActualPaid hReferencePaid).trans (by linarith))

end EulerLean.Patch.SourceReceiverAsymptoticDirection
