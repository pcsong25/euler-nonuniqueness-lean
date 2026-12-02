import EulerLean.Patch.OriginalJointCanonicalPhase
import EulerLean.Patch.OriginalOrdinaryArcStages
import EulerLean.Patch.OriginalMeasuredSectionContinuity
import EulerLean.Patch.MaterialReceiverSectionPhase
import EulerLean.Patch.SelectedQuietPhaseDriftC1

/-! The single real representative of the fixed section rotation is used
at every ordinary measured arc. Both original clocks and the signed
actual line angle remain visible in the transmitted relative phase. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredDirection
open Set MeasureTheory Euler Vortex FullChartSmooth PhasePrimitive
open SourceNormalizationJetsC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1
open scoped Topology

def sectionAngle (Q : Circle) : ℝ := Complex.arg (Q : Plane)
def outgoingAngle (θ : ℝ→ℝ) (a : ℝ) (Q : Circle) : ℝ := θ a+sectionAngle Q
def outgoingConstant (Ta hStar : ℝ) (Q : Circle) : ℝ := Ta+P hStar+sectionAngle Q

theorem exp_outgoingAngle (θ : ℝ→ℝ) (a : ℝ) (Q : Circle) :
    Circle.exp (outgoingAngle θ a Q)=Circle.exp (θ a)*Q := by
  rw [outgoingAngle,Circle.exp_add,sectionAngle,Circle.exp_arg]

private theorem primitive_bound : ∃ Cp:ℝ,0<Cp ∧
    (∀u∈Icc (-(1:ℝ)/16) (1/16),∀v∈Icc (-(1:ℝ)/16) (1/16),|P u-P v|≤Cp*|u-v|) ∧
    ∀u∈Icc (-(1:ℝ)/16) (1/16),|P u|≤Cp*|u| := by
  obtain ⟨Cp,hCp,hBound⟩:=PhasePrimitive.exists_bound_deriv_P_near_zero
  have hd (s:ℝ) (hs:s∈Icc (-(1:ℝ)/16) (1/16)) :
      HasDerivWithinAt P (deriv P s) (Icc (-(1:ℝ)/16) (1/16)) s := by
    have hh:=PhasePrimitive.hasDerivAt_P (u:=s) (by linarith only [hs.1])
    rw [hh.deriv]
    exact hh.hasDerivWithinAt
  have hD (s:ℝ) (hs:s∈Icc (-(1:ℝ)/16) (1/16)) : ‖deriv P s‖≤Cp := by
    rw [Real.norm_eq_abs]
    exact hBound s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hLip (u:ℝ) (hu:u∈Icc (-(1:ℝ)/16) (1/16)) (v:ℝ) (hv:v∈Icc (-(1:ℝ)/16) (1/16)) :
      |P u-P v|≤Cp*|u-v| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-(1:ℝ)/16) (1/16)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hD hv hu
  refine ⟨Cp,hCp,hLip,?_⟩
  intro u hu
  simpa only [P_zero,sub_zero] using hLip u hu 0 (by norm_num)

/-- Corrected angular drift and the TRUE measured arc-time error are
combined before any small-scale substitution. -/
theorem direction_bound {τ ta sout Ta hStar ePhase eEntry eInitial Ctime Δ : ℝ}
    (hτ : τ≠0) (θ U : ℝ→ℝ) (Q : Circle)
    (hPhase : |(θ (ta/τ)+ta/τ-P (U (ta/τ)))-(θ 0-P (U 0))|≤ePhase)
    (hEntry : |P (U (ta/τ))-P hStar|≤eEntry) (hInitial : |P (U 0)|≤eInitial)
    (hTime : |sout-Ta|≤Ctime*Δ) :
    |outgoingAngle θ (ta/τ) Q-(θ 0-(ta+τ*sout)/τ+outgoingConstant Ta hStar Q)|≤
      ePhase+eEntry+eInitial+Ctime*Δ := by
  have he : outgoingAngle θ (ta/τ) Q-(θ 0-(ta+τ*sout)/τ+outgoingConstant Ta hStar Q)=
      (((θ (ta/τ)+ta/τ-P (U (ta/τ)))-(θ 0-P (U 0)))+
        (P (U (ta/τ))-P hStar)-P (U 0))+(sout-Ta) := by
    dsimp only [outgoingAngle,outgoingConstant]
    field_simp [hτ]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hPhase hEntry)) hInitial)) hTime)


/-- The literal discrepancy already used by the SAME full arc packet. -/
def arcError (q L Tplus cstar Cgeometry CArc C ta phase : ℝ)
    (uRef : ℝ→VortexState) (n : ℕ) (μ : ℕ→Fin 4→ℝ→Plane→ℝ) : ℝ :=
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let ν:=SourceNormalizationExteriorC1.components ta τ d (μ n)
  let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-
    SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
  let ref:=SourceArcCenteredReference.reference (Circle.exp (phase-0)) uRef
  let ρ:=Scales.SourceArcErrorSmall.errorBound q L cstar Cgeometry (8*(CArc+C)) n
  (‖Yc 0-ref 0‖+Tplus*ρ)*Real.exp ((3/cstar^2)*Tplus)

/-- Section uniqueness identifies a given measured root with the true
root inside the original packet, without selecting a second section. -/
theorem measured_time_error
    {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta phase sout : ℝ} {N k : ℕ}
    {uRef uOut : ℝ→VortexState} {Q : Circle} {Ω : ℝ→Plane→ℝ}
    {μ : ℕ→Fin 4→ℝ→Plane→ℝ}
    (hArc : OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target T ta phase uRef uOut Q N k Ω μ)
    (hs : sout∈Icc (0:ℝ) (Ta+b))
    (hRoot : OriginalMeasuredSectionContinuity.measuredRadius q L ta (k+1) (μ (k+1)) sout=8*K^2) :
    |sout-Ta|≤Ctime*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ := by
  obtain ⟨s,_,_,_,hUnique,hTime,_⟩:=hArc.2.2
  have he:sout=s:=hUnique sout hs hRoot
  simpa only [he,arcError] using hTime


private theorem continuous_physical_centers
    {q L B : ℝ} {N : ℕ} {hq0 : 1<q} (hq : 3≤q)
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState)
    {e : ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) (n : Fin (N+1)) :
    Continuous (fun z : ℝ×Icc (0:ℝ) 1=>fun i:Fin 4=>CorrectedEnergyStatic.center
      (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i z.2)) := by
  have hd:=Scales.d_pos q L n
  have hk: (n:ℕ)≤N:=Nat.le_of_lt_succ n.isLt
  have hNorm:=OriginalJointTaggedConfiguration.continuous_centers hq p v hTag n
  have hScale (z : ℝ×Icc (0:ℝ) 1) (i:Fin 4) :
      CorrectedEnergyStatic.center (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i z.2)=
        Scales.d q L n • CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
          (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i z.2)) := by
    let μ:=TriggeredHierarchyEulerParameterFamily.tag p v e z.1 (n,i)
    have hAt:=(hTag z.1).2.2.2.2 (n,i)
    have hTop:MemLp (μ z.2) ⊤ volume:=(hAt.2.2.2.1 z.2 z.2.2).2.2.1
    obtain ⟨Rt,_,hSupp⟩:=hAt.2.2.2.2
    have hm:=SourceProbabilityMoments.centroid hd hTop (hSupp z.2 z.2.2)
    have he:=congrArg (fun y:Plane=>Scales.d q L n • y) hm.2.2
    simp only [smul_smul,mul_inv_cancel₀ hd.ne',one_smul] at he
    simpa only [TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hk,μ] using he.symm
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp hNorm).const_smul (Scales.d q L n)).congr
    (fun z=>(hScale z i).symm)

/-- The true physical line is jointly continuous before selecting any
section; no global source-chart coordinate is used for this topology. -/
theorem continuous_original_line
    {q L B : ℝ} {N k : ℕ} {hq0 : 1<q} (hq : 3≤q) (hk : k+1≤N)
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState)
    {e : ∀ ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p v e) :
    Continuous (fun z : ℝ×Icc (0:ℝ) 1=>MaterialReceiverSectionPhase.line
      (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1) k z.2) := by
  have hMean (n : Fin (N+1)) : Continuous (fun z : ℝ×Icc (0:ℝ) 1=>
      SourceMeanCenter.mean (fun i:Fin 4=>TransportMoment.centroid
        (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i)) z.2) := by
    have hc:=continuous_physical_centers hq p v hTag n
    change Continuous (fun z : ℝ×Icc (0:ℝ) 1=>(Fintype.card (Fin 4):ℝ)⁻¹ •
      ∑i:Fin 4,CorrectedEnergyStatic.center (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i z.2))
    exact (continuous_finsetSum _ (fun i _=>(continuous_apply i).comp hc)).const_smul
      ((Fintype.card (Fin 4):ℝ)⁻¹)
  exact (hMean ⟨k,Nat.lt_succ_of_le ((Nat.le_succ _).trans hk)⟩).sub
    (hMean ⟨k+1,Nat.lt_succ_of_le hk⟩)

private theorem line_re_pos {q L δ ap T te S:ℝ} {k N:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hte:0≤te) (hS:0≤S) (hδ:δ≤1/64)
    (hLine:SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap T te S k N Ω μ) :
    0<(MaterialReceiverSectionPhase.line μ k te).re := by
  let gap:=Scales.R L k-Scales.R L (k+1)
  let g:=MaterialReceiverSectionPhase.line μ k te
  let z:=gap⁻¹ • g
  have hgap:0<gap:=hLine.1.1
  have ht:(0:ℝ)∈Icc (-(te/Scales.tau q L k)) S:=
    ⟨neg_nonpos.mpr (div_nonneg hte (Scales.tau_pos q L k).le),hS⟩
  have hz:= (hLine.2.2.2 0 ht).1
  simp only [mul_zero,add_zero] at hz
  change ‖z-1‖≤3*δ at hz
  have hzr:0<z.re := by
    have hlow:= (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    simp only [Complex.sub_re,Complex.one_re] at hlow
    linarith only [hlow,hz,hδ]
  change 0<g.re
  have he:z.re=gap⁻¹*g.re:=by simp only [z,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he] at hzr
  exact (mul_pos_iff.mp hzr).resolve_right (by intro h;exact (not_lt_of_ge (inv_pos.mpr hgap).le h.1)) |>.2

/-- The actual line stays in the right half-plane. Its principal argument
is therefore jointly continuous, with no angle choice along the section. -/
theorem continuous_original_line_arg {X:Type*} [TopologicalSpace X]
    {q L B δ ap:ℝ} {N k:ℕ} {hq0:1<q} (hq:3≤q) (hk:k+1≤N)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (ψ t:X→ℝ) (hψ:Continuous ψ) (ht:Continuous t)
    (ht0:∀x,0≤t x) (ht1:∀x,t x≤1) (hδ:δ≤1/64)
    (T S:X→ℝ) (hS:∀x,0≤S x)
    (hLine:∀x,SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap (T x) (t x) (S x)
      k N (e (ψ x)).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x))) :
    Continuous (fun x=>Complex.arg (MaterialReceiverSectionPhase.line
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) k (t x))) := by
  let tt:X→Icc (0:ℝ) 1:=fun x=>⟨t x,ht0 x,ht1 x⟩
  have htt:Continuous tt:=ht.subtype_mk _
  have hc0:=continuous_original_line (q:=q) (L:=L) (B:=B) (N:=N) (k:=k)
    (hq0:=hq0) (e:=e) hq hk p v hTag
  have hc:Continuous (fun x=>MaterialReceiverSectionPhase.line
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) k (t x)) :=
    Continuous.comp
      (g:=fun z:ℝ×Icc (0:ℝ) 1=>MaterialReceiverSectionPhase.line
        (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1) k z.2)
      (f:=fun x:X=>(ψ x,tt x)) hc0 (hψ.prodMk htt)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hr:0<(MaterialReceiverSectionPhase.line
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) k (t x)).re :=
    line_re_pos (q:=q) (L:=L) (δ:=δ) (ap:=ap) (T:=T x) (te:=t x) (S:=S x)
      (k:=k) (N:=N) (Ω:=(e (ψ x)).vorticity)
      (μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) (ht0 x) (hS x) hδ (hLine x)
  exact (Complex.continuousAt_arg (Or.inl hr)).comp
    (f:=fun x:X=>MaterialReceiverSectionPhase.line
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) k (t x)) (hc.continuousAt)

/-- The original angular price, with physical-zero age and the original
stable, action, midpoint and squared-width contributions. -/
def angularPrice (q L C ta:ℝ) (n:ℕ) : ℝ :=
  let τ:=Scales.tau q L n
  (|HierarchySourceStableBoundC1.stableConstant (2*C)|+
    |HierarchySourceActionIntegralC1.actionConstant (2*C)| *(ta/τ))*Scales.ReferenceBox.width q L n+
  (|HierarchySourceMidpointScaleC1.offsetConstant (2*C)| *Scales.h L^(3*Scales.beta q)*
    Scales.R L n^(9*Scales.alpha q)+Scales.h L^Scales.beta q)*τ+
  (4*(2*C)*(8192+256))*(Scales.eta q L n)^2

/-- OUTPUT: the whole canonical angular packet is retained before the
new outgoing direction estimate. -/
def AngularData (q L C Cphase ta:ℝ) (n:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (θ:ℝ→ℝ) : Prop :=
  let τ:=Scales.tau q L n
  let S:=ta/τ
  let γ:=fun s=>axes q L n μ (time 0 τ s)
  let U:=fun s=>ActualSaddle.U (γ s).1.1 (γ s).1.2
  let R:=fun s=>θ s+s-P (U s)
  AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc (0:ℝ) S) ∧ θ 0=0 ∧
  (∀s∈Icc (0:ℝ) S,γ s=inverseTuple
    ((Intrinsic.A (γ s).1.1 (γ s).1.2,U s,ActualSaddle.V (γ s).1.1 (γ s).1.2),(θ s,(γ s).2))) ∧
  AbsolutelyContinuousOnInterval U 0 S ∧ AbsolutelyContinuousOnInterval R 0 S ∧
  IntervalIntegrable (fun s=>|deriv R s|) volume 0 S ∧
  ∀s∈Icc (0:ℝ) S,(∫v in 0..s,|deriv R v|)≤Cphase*angularPrice q L C ta n*s ∧
    |R s-R 0|≤Cphase*angularPrice q L C ta n*s

private theorem initial_axes_eq {q L B:ℝ} {N:ℕ} {hq0:1<q}
    {p:QuietHierarchyEulerParameterFamily.Parameters q L B N} {u:ℝ→VortexState}
    {eQ:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hLower:HierarchyQuietSelectedTriggeredInitializationC1.LowerMatchingData q L B N p u eQ eT)
    (ψ:ℝ) (n:Fin (N+1)) (hn:(n:ℕ)<N) :
    axes q L n (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) 0=
      axes q L n (QuietHierarchyInitialCarrier.tag eQ p) 0 := by
  unfold axes
  congr 1
  funext i
  rw [(hLower ψ n hn i).2.2.1]

/-- On the SAME original family, canonical angular drift and the SAME
measured section imply the transmitted direction law. The quiet entry
and initial values are paid, rather than replaced by zero. -/
theorem exists_on_original_entries {X:Type*} [TopologicalSpace X] :
    ∃ Cphase Cp:ℝ,0<Cphase ∧ 0<Cp ∧
    ∀ {q L B δ rn C ε η hStar Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      K ap Rp Cpair Cgrowth target:ℝ}
    (_hq:3≤q) (_hδ:0<δ) (_hδmax:δ≤1/64) (_hr:0<rn) (_hrmax:rn≤1/16) (_hC:1≤C)
    (_hh:hStar∈Icc (-(1:ℝ)/16) (1/16))
    (degrees:Finset ℕ) (_hNum:QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N k:ℕ} {hq0:1<q} (_hk:k+1<N)
    {p:QuietHierarchyEulerParameterFamily.Parameters q L B N} {u:ℝ→VortexState}
    {eQ:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (_hQuiet:HierarchyQuietSelectedTriggeredInitializationC1.QuietData q L B δ rn C N eQ p)
    (_hTag:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (_hLower:HierarchyQuietSelectedTriggeredInitializationC1.LowerMatchingData q L B N p u eQ eT)
    (ψ ta:X→ℝ) (_hψ:Continuous ψ) (_hta:Continuous ta)
    (_hta0:∀x,0<ta x) (_hta1:∀x,ta x≤1)
    (T phase sout:X→ℝ) (uRef uOut:ℝ→VortexState) (Q:Circle),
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
    (∀x,OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cpair Cgrowth target (T x) (ta x) (phase x) uRef uOut Q N k
        (eT (ψ x)).vorticity (μ x)) →
    (∀x,sout x∈Icc (0:ℝ) (Ta+b)) →
    (∀x,OriginalMeasuredSectionContinuity.measuredRadius q L (ta x) n (μ x n) (sout x)=8*K^2) →
    ∃θ:X→ℝ→ℝ,
      (∀x,AngularData q L C Cphase (ta x) n (μ x) (θ x)) ∧
      Continuous (fun z:unitInterval×X=>θ z.2 ((ta z.2/τ)*(z.1:ℝ))) ∧
      Continuous (fun x=>outgoingAngle (θ x) (ta x/τ) Q) ∧
      ∀x,
        |outgoingAngle (θ x) (ta x/τ) Q-
          (θ x 0-(ta x+τ*sout x)/τ+outgoingConstant Ta hStar Q)|≤
          Cphase*angularPrice q L C (ta x) n*(ta x/τ)+
          2*Cp*|B| *Scales.ReferenceBox.width q L n+
          Ctime*arcError q L Tplus cstar Cgeometry CArc C (ta x) (phase x) uRef n (μ x) ∧
        ∀φ:ℝ,axes q L n (μ x) (ta x)=inverseTuple
          ((Intrinsic.A (axes q L n (μ x) (ta x)).1.1 (axes q L n (μ x) (ta x)).1.2,
            ActualSaddle.U (axes q L n (μ x) (ta x)).1.1 (axes q L n (μ x) (ta x)).1.2,
            ActualSaddle.V (axes q L n (μ x) (ta x)).1.1 (axes q L n (μ x) (ta x)).1.2),
              (φ,(axes q L n (μ x) (ta x)).2)) →
          Circle.exp (outgoingAngle (θ x) (ta x/τ) Q)=Circle.exp φ*Q := by
  obtain ⟨Cphase,hCphase,hBound⟩:=OriginalJointCanonicalPhase.exists_bound (X:=X)
  obtain ⟨Cp,hCp,hLip,hPabs⟩:=primitive_bound
  refine ⟨Cphase,Cp,hCphase,hCp,?_⟩
  intro q L B δ rn C ε η hStar Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
    K ap Rp Cpair Cgrowth target hq hδ hδmax hr hrmax hC hh degrees hNum
    N k hq0 hk p u eQ eT hQuiet hTag hLower ψ ta hψ hta hta0 hta1
    T phase sout uRef uOut Q
  dsimp only
  intro hMacro hBox hCore hVar hCross hArc hsout hRoot
  let n:Fin (N+1):=⟨k+1,Nat.lt_succ_of_lt hk⟩
  let τ:=Scales.tau q L n
  let μ:=fun x=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT (ψ x)
  let μQ:=QuietHierarchyInitialCarrier.tag eQ p
  have hτ:0<τ:=Scales.tau_pos q L n
  obtain ⟨θ,hθ,hJoint,hEnd,hAgree⟩:=hBound hq hδ hδmax hr hrmax hC degrees hNum hQuiet hTag hLower
    ψ ta hψ hta hta0 hta1 n hk hMacro hBox hCore hVar
  refine ⟨θ,hθ,hJoint,?_,?_⟩
  · exact hEnd.add continuous_const
  intro x
  have hS:ta x/τ∈Icc (0:ℝ) (ta x/τ):=⟨div_nonneg (hta0 x).le hτ.le,le_rfl⟩
  have hClock:time 0 τ (ta x/τ)=ta x:=by
    dsimp only [time]
    field_simp [hτ.ne']
    ring
  have hBounds:=OriginalReceiverStoppedCharts.on_event (te:=0) (S:=ta x/τ)
    hq hδ hδmax hr hrmax hC (hta0 x) (hta1 x) degrees hNum hQuiet hTag hLower
    (ψ x) n hk le_rfl (div_nonneg (hta0 x).le hτ.le)
    (by change 0+τ*(ta x/τ)≤ta x;rw [zero_add,mul_div_cancel₀ _ hτ.ne'])
    (hMacro x) (hBox x) (hCore x) (hVar x)
  have hQentry:|unstable q L n μQ (ta x)|≤|B| *Scales.ReferenceBox.width q L n:=by
    have hb:=(hBounds.2 (ta x/τ) hS).1
    change |unstable q L n μQ (time 0 τ (ta x/τ))|≤_ at hb
    rwa [hClock] at hb
  have hQzero:|unstable q L n μQ 0|≤|B| *Scales.ReferenceBox.width q L n:=by
    simpa only [ActualReceiverShapeBounds.state,time,mul_zero,add_zero,ite_true] using
      (hBounds.2 0 ⟨le_rfl,hS.1⟩).1
  let U:=fun s=>ActualSaddle.U (axes q L n (μ x) (time 0 τ s)).1.1
    (axes q L n (μ x) (time 0 τ s)).1.2
  have hUentry:U (ta x/τ)=unstable q L n (μ x) (ta x):=by
    dsimp only [U]
    rw [hClock]
    exact (SourceQuietChartPaths.coordinates (hBox x (ta x) ⟨(hta0 x).le,le_rfl⟩)).1.symm
  have hUzero:U 0=unstable q L n μQ 0:=by
    dsimp only [U]
    simp only [time,mul_zero,add_zero]
    rw [←(SourceQuietChartPaths.coordinates (hBox x 0 ⟨le_rfl,(hta0 x).le⟩)).1]
    exact congrArg (fun a:AxesOffset=>ContinuousUnstableObservable.value a.1)
      (initial_axes_eq hLower (ψ x) n hk)
  have hNearEntry:U (ta x/τ)∈Icc (-(1:ℝ)/16) (1/16):=by
    rw [hUentry]
    simpa only [mem_Icc,neg_div,unstable] using
      abs_le.mp (SourceQuietChartPaths.coordinates (hBox x (ta x) ⟨(hta0 x).le,le_rfl⟩)).2.2.2.1
  have hNearZero:U 0∈Icc (-(1:ℝ)/16) (1/16):=by
    dsimp only [U]
    simp only [time,mul_zero,add_zero]
    rw [←(SourceQuietChartPaths.coordinates (hBox x 0 ⟨le_rfl,(hta0 x).le⟩)).1]
    simpa only [mem_Icc,neg_div,unstable] using
      abs_le.mp (SourceQuietChartPaths.coordinates (hBox x 0 ⟨le_rfl,(hta0 x).le⟩)).2.2.2.1
  have hPrimitiveEntry:|P (U (ta x/τ))-P hStar|≤Cp*|B| *Scales.ReferenceBox.width q L n:=by
    have hc:U (ta x/τ)-hStar=unstable q L n μQ (ta x):=by
      rw [hUentry]
      linarith only [hCross x]
    exact ((hLip _ hNearEntry _ hh).trans_eq (by rw [hc])).trans
      ((mul_le_mul_of_nonneg_left hQentry hCp.le).trans_eq (by ring))
  have hPrimitiveZero:|P (U 0)|≤Cp*|B| *Scales.ReferenceBox.width q L n:=by
    exact ((hPabs _ hNearZero).trans_eq (by rw [hUzero])).trans
      ((mul_le_mul_of_nonneg_left hQzero hCp.le).trans_eq (by ring))
  have hPhase:=((hθ x).2.2.2.2.2.2.2 (ta x/τ) hS).2
  simp only [add_zero] at hPhase
  have hTime:=measured_time_error (hArc x) (hsout x) (hRoot x)
  refine ⟨?_,?_⟩
  · have hb:=direction_bound hτ.ne' (θ x) U Q hPhase hPrimitiveEntry hPrimitiveZero hTime
    convert hb using 1
    dsimp only [angularPrice,n,τ,μ]
    ring
  · intro φ hφ
    have he:=hAgree x (ta x/τ) hS φ (by dsimp only;rw [hClock];exact hφ)
    rw [exp_outgoingAngle,←he]

/-- Both negative physical clock contributions and the signed actual
line angle are retained in the relative phase at the measured section. -/
theorem relative_bound {q L δ ap T tout S θzero φzero Cout Θ eD eQ:ℝ}
    {k N:ℕ} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hte:0≤tout) (hS:0≤S) (hδ:δ≤1/64)
    (hLine:SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap T tout S k N Ω μ)
    (φQ:ℝ→ℝ)
    (hD:|Θ-(θzero-tout/Scales.tau q L (k+1)+Cout)|≤eD)
    (hQ:|φQ tout-(φzero-tout/Scales.tau q L k)|≤eQ) :
    let Cline:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    |MaterialReceiverSectionPhase.relative μ k tout Θ φQ-
      (θzero+φzero+Cout+Real.pi/4-tout/Scales.tau q L (k+1)-tout/Scales.tau q L k)|≤
      eD+eQ+3*Cline*(tout/Scales.tau q L k)*
        (Scales.tau q L k*Scales.h L^Scales.beta q+Scales.positionRatio q L k) := by
  dsimp only
  have hAngle:=(MaterialReceiverSectionPhase.at_entry hte hS hδ hLine).2
  have he:MaterialReceiverSectionPhase.relative μ k tout Θ φQ-
      (θzero+φzero+Cout+Real.pi/4-tout/Scales.tau q L (k+1)-tout/Scales.tau q L k)=
      (Θ-(θzero-tout/Scales.tau q L (k+1)+Cout))+
      (φQ tout-(φzero-tout/Scales.tau q L k))-2*Complex.arg (MaterialReceiverSectionPhase.line μ k tout):=by
    dsimp only [MaterialReceiverSectionPhase.relative]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hD hQ)) hAngle)

/-- The lower quiet phase is the genuine selected original lift. Its
negative receiver-clock term is paid by the quiet drift theorem, on the
same physical outgoing query used by the donor direction and actual line. -/
theorem relative_on_quiet_history
    {q L B δ rn C ε η Cphase Cres Cevt Cb Tquiet Tline tout Sline θzero Cout Θ eD ap:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hr:0<rn) (hrmax:rn≤1/16)
    (hC:1≤C) (hCphase:0≤Cphase) (hT:0<Tquiet) (hT1:Tquiet≤1)
    (degrees:Finset ℕ) (hNum:QuietNumericalData q L B ε δ rn η (2*C) degrees)
    {N:ℕ} {hq0:1<q}
    {p:QuietHierarchyEulerParameterFamily.Parameters q L B N}
    {eQ:∀p:QuietHierarchyEulerParameterFamily.Parameters q L B N,
      LagrangianEulerEvolution q hq0 (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {u:ℝ→VortexState}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hQuiet:QuietData q L B δ rn C N eQ p)
    (hBudget:HierarchyQuietSelectedAngularPatchC1.QuietPatchBudgetData q L δ rn (2*C) N
      (eQ p).vorticity (QuietHierarchyInitialCarrier.tag eQ p))
    (hStable:HierarchyQuietSelectedStableRateC1.QuietStableData q L (2*C) Cb N
      (QuietHierarchyInitialCarrier.tag eQ p))
    (hGrowth:HierarchyQuietSelectedScaledPhaseC1.QuietOffsetGrowthData q L Cevt N
      (QuietHierarchyInitialCarrier.tag eQ p))
    (k:Fin (N+1)) (φQ:ℝ→ℝ)
    (hWitness:HierarchyQuietSelectedRelativePhaseC1.PhaseWitnessData q L δ 0
      (Tquiet/Scales.tau q L k) Cphase Cres k N (eQ p).vorticity
        (QuietHierarchyInitialCarrier.tag eQ p) φQ)
    (ψ:ℝ) (hte:0≤tout) (hEnd:tout≤Tquiet) (hS:0≤Sline)
    (hLine:SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap Tline tout Sline k N
      (eT ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ))
    (hD:|Θ-(θzero-tout/Scales.tau q L ((k:ℕ)+1)+Cout)|≤eD) :
    let D:=SelectedQuietPhaseDriftHelper.driftConstant B (2*C) Cphase Cevt
    let s:=tout/Scales.tau q L k
    let Cline:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    |MaterialReceiverSectionPhase.relative (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ) k tout Θ φQ-
      (θzero+Cout+Real.pi/4-tout/Scales.tau q L ((k:ℕ)+1)-tout/Scales.tau q L k)|≤
      eD+D*Scales.ReferenceBox.width q L k*(s+s^2)+
        3*Cline*s*(Scales.tau q L k*Scales.h L^Scales.beta q+Scales.positionRatio q L k) := by
  have hτ:=Scales.tau_pos q L k
  have hs:tout/Scales.tau q L k∈Icc (0:ℝ) (Tquiet/Scales.tau q L k):=
    ⟨div_nonneg hte hτ.le,(div_le_div_iff_of_pos_right hτ).mpr hEnd⟩
  have hQ:= (SelectedQuietPhaseDriftHelper.quiet_drift hq hδ hδmax hr hrmax hC hCphase hT hT1
    degrees hNum hQuiet hBudget hStable hGrowth k φQ hWitness).2.2.2 _ hs
  have hClock:time 0 (Scales.tau q L k) (tout/Scales.tau q L k)=tout:=by
    simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  simp only [hClock] at hQ
  have hb:=relative_bound (θzero:=θzero) (φzero:=0) hte hS hδmax hLine φQ hD
    (by simpa only [zero_sub,sub_neg_eq_add] using hQ)
  simpa only [add_zero] using hb

/-- The SAME real relative phase varies continuously with the original
angle and the measured physical section. The actual line argument uses
the proved half-plane, not an additional phase adjustment. -/
theorem continuous_relative_on_original {X:Type*} [TopologicalSpace X]
    {q L B δ ap:ℝ} {N k:ℕ} {hq0:1<q} (hq:3≤q) (hk:k+1≤N)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e)
    (ψ t Θ:X→ℝ) (hψ:Continuous ψ) (ht:Continuous t) (hΘ:Continuous Θ)
    (ht0:∀x,0≤t x) (ht1:∀x,t x≤1) (hδ:δ≤1/64)
    (T S:X→ℝ) (hS:∀x,0≤S x)
    (hLine:∀x,SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap (T x) (t x) (S x)
      k N (e (ψ x)).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)))
    (φQ:ℝ→ℝ) (hφQ:ContinuousOn φQ (Icc (0:ℝ) 1)) :
    Continuous (fun x=>MaterialReceiverSectionPhase.relative
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)) k (t x) (Θ x) φQ) := by
  have hArg:=continuous_original_line_arg (q:=q) (L:=L) (B:=B) (δ:=δ) (ap:=ap)
    (N:=N) (k:=k) (hq0:=hq0) (e:=e) hq hk p v hTag ψ t hψ ht ht0 ht1 hδ T S hS hLine
  have hQuiet:Continuous (fun x=>φQ (t x)):=
    hφQ.comp_continuous ht (fun x=>⟨ht0 x,ht1 x⟩)
  exact ((hΘ.add hQuiet).add continuous_const).sub (continuous_const.mul hArg)

end EulerLean.Patch.OriginalMeasuredDirection
