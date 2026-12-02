import EulerLean.Vortex.ExitMap
import EulerLean.Vortex.SourceOutgoingReferenceNorms
import EulerLean.Patch.OriginalMeasuredSectionContinuity
import EulerLean.Patch.OriginalMeasuredDirection
import EulerLean.Patch.OutgoingStageRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual section directions are defined by the auxiliary isolated orbit,
with one small continuous correction to the retained reference lift. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualMeasuredScatteringDirection
open Set Filter MeasureTheory Euler Vortex ConfigurationField RotationNormalization
open scoped Topology

private theorem argument_bound {z:Plane} (hz:‖z‖=1) (hr:0<z.re) :
    |Complex.arg z|≤(Real.pi/2)*‖z-1‖ := by
  have ha:|Complex.arg z|≤Real.pi/2:=Complex.abs_arg_le_pi_div_two_iff.mpr hr.le
  have hs:=Real.mul_abs_le_abs_sin ha
  rw [Complex.sin_arg,hz,div_one] at hs
  have hi:|z.im|≤‖z-1‖:=by simpa only [Complex.sub_im,Complex.one_im,sub_zero] using Complex.abs_im_le_norm (z-1)
  have hDiv:2*|Complex.arg z|/Real.pi≤‖z-1‖:=by simpa only [div_mul_eq_mul_div] using hs.trans hi
  have hp:2*|Complex.arg z|≤‖z-1‖*Real.pi:=(div_le_iff₀ Real.pi_pos).mp hDiv
  nlinarith only [hp]

private theorem rotation_difference (p q:Circle) (x:Configuration) :
    ‖rotateConfiguration p x-rotateConfiguration q x‖≤‖(p:Plane)-(q:Plane)‖*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  change ‖(p:Plane)*x i-(q:Plane)*x i‖≤_
  rw [←sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)

private theorem matched_error {x z:Configuration} {p q:Circle} {δ:ℝ}
    (h:‖x-rotateConfiguration p z‖≤δ) :
    ‖x-rotateConfiguration q z‖≤δ+‖(p:Plane)-(q:Plane)‖*‖z‖ := by
  exact (norm_sub_le_norm_sub_add_norm_sub x (rotateConfiguration p z) (rotateConfiguration q z)).trans
    (add_le_add h (rotation_difference p q z))

private theorem vector_rotation (p:Circle) (y:Configuration) :
    GeneralPairs.d₁ (rotateConfiguration p y)=rotation p (GeneralPairs.d₁ y) := by
  exact ((rotation p).map_sub (y 0) (y 2)).symm

private theorem normalized_rotation (p:Circle) (v:Plane) :
    ExitMap.normalized (rotation p v)=rotation p (ExitMap.normalized v) := by
  change (p:Plane)*v/(‖rotation p v‖:Plane)=(p:Plane)*(v/(‖v‖:Plane))
  rw [LinearIsometryEquiv.norm_map]
  ring

/-- The canonical auxiliary exit map commutes with the retained fixed physical
rotation. Local uniqueness identifies its selected orbit, rather than identifying
independent choices of isolated trajectories by fiat. -/
private theorem rotation_data {x:Configuration} {K:ℝ} {e:Plane}
    (hK:1024≤K) (he:‖e‖=1) (hx:NeighborComparison.InitialMargins K e x) (p:Circle) :
    ExitMap.IsForwardOrbit (rotateConfiguration p x) (ExitMap.selectedOrbit (rotateConfiguration p x)) ∧
    (∀t∈Ici (0:ℝ),ExitMap.selectedOrbit (rotateConfiguration p x) t=rotateConfiguration p (ExitMap.selectedOrbit x t)) ∧
    NeighborScattering.velocity₁ (ExitMap.selectedOrbit (rotateConfiguration p x))=
      rotation p (NeighborScattering.velocity₁ (ExitMap.selectedOrbit x)) := by
  obtain ⟨hy₀,a,ha,hy⟩:=ExitMap.selectedOrbit_spec_of_margins hK he hx
  have hm:NeighborComparison.InitialMargins K e (ExitMap.selectedOrbit x 0):=by rw [hy₀];exact hx
  have hp:=ExitMap.provisional_on_Ici ha (by linarith : 128≤K) he
    (fun t ht=>(hy t ht).2) (fun t ht=>(hy t ht).1) hm
  have hLimits:=NeighborScattering.pair_limits_of_provisional ha (by linarith : 16≤K) he
    (fun t ht=>(hy t ht).2) (fun t ht=>(hy t ht).1) hp
  have hRot:ExitMap.IsForwardOrbit (rotateConfiguration p x)
      (fun t=>rotateConfiguration p (ExitMap.selectedOrbit x t)) := by
    refine ⟨by simp only [hy₀],a,ha,?_⟩
    intro t ht
    exact ⟨configuration_collisionFree_rotation p (hy t ht).1,hasDerivAt_rotateConfiguration p (hy t ht).2⟩
  have hEq:=ExitMap.selectedOrbit_eq hRot
  have hi:(∫t in Ioi (0:ℝ),GeneralPairs.d₁ (ConfigurationField.field
      (ExitMap.selectedOrbit (rotateConfiguration p x) t)))=
      ∫t in Ioi (0:ℝ),rotation p (GeneralPairs.d₁ (ConfigurationField.field (ExitMap.selectedOrbit x t))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change GeneralPairs.d₁ (ConfigurationField.field (ExitMap.selectedOrbit (rotateConfiguration p x) t))=
      rotation p (GeneralPairs.d₁ (ConfigurationField.field (ExitMap.selectedOrbit x t)))
    rw [hEq t (by change (0:ℝ)≤t;exact ht.le),field_rotation,vector_rotation]
  have hcomm:(∫t in Ioi (0:ℝ),rotation p (GeneralPairs.d₁ (ConfigurationField.field (ExitMap.selectedOrbit x t))))=
      rotation p (∫t in Ioi (0:ℝ),GeneralPairs.d₁ (ConfigurationField.field (ExitMap.selectedOrbit x t))) := by
    simpa only [LinearIsometryEquiv.coe_coe''] using
      (rotation p:Plane→L[ℝ]Plane).integral_comp_comm hLimits.1
  have hv:NeighborScattering.vectorLimit₁ (ExitMap.selectedOrbit (rotateConfiguration p x))=
      rotation p (NeighborScattering.vectorLimit₁ (ExitMap.selectedOrbit x)) := by
    unfold NeighborScattering.vectorLimit₁
    rw [hEq 0 (by change (0:ℝ)≤0;exact le_rfl),vector_rotation,hi,hcomm,map_add]
  refine ⟨ExitMap.selectedOrbit_spec ⟨_,hRot⟩,hEq,?_⟩
  unfold NeighborScattering.velocity₁
  rw [hv,kernel_rotation,←map_neg]

theorem exitDirection_rotation {x:Configuration} {K:ℝ} {e:Plane}
    (hK:1024≤K) (he:‖e‖=1) (hx:NeighborComparison.InitialMargins K e x) (p:Circle) :
    ExitMap.exitDirection (rotateConfiguration p x)=rotation p (ExitMap.exitDirection x) := by
  unfold ExitMap.exitDirection
  rw [(rotation_data hK he hx p).2.2,normalized_rotation]

/-- The genuine fixed outgoing source supplies the actual isolated exit map;
none of its continuity or Lipschitz conclusions is assumed. -/
private theorem source_map {u:ℝ→VortexState} {a K C₀:ℝ} (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u) :
    ExitMap.exitDirection (ReferenceMargins.reference u)=1 ∧
    (∀x:Configuration,(∀i:Fin 4,‖x i-ReferenceMargins.reference u i‖<1/4096) →
      ExitMap.IsForwardOrbit x (ExitMap.selectedOrbit x) ∧ NeighborScattering.velocity₁ (ExitMap.selectedOrbit x)≠0 ∧
      Tendsto (fun t=>GeneralPairs.m₁ (ConfigurationField.field (ExitMap.selectedOrbit x t))) atTop
        (𝓝 (NeighborScattering.velocity₁ (ExitMap.selectedOrbit x))) ∧ ‖ExitMap.exitDirection x‖=1) ∧
    ∀x z:Configuration,(∀i:Fin 4,‖x i-ReferenceMargins.reference u i‖<1/4096) →
      (∀i:Fin 4,‖z i-ReferenceMargins.reference u i‖<1/4096) →
      ‖ExitMap.exitDirection x-ExitMap.exitDirection z‖≤144*‖x-z‖ := by
  have h:=ExitMap.exit_map_on_reference ha hK (fun t ht=>(hSource.1 t ht).2) (fun t ht=>(hSource.1 t ht).1)
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1
  rw [hSource.2.2.2.2.2.2.1] at h
  exact h

private theorem near_margins {u:ℝ→VortexState} {a K C₀:ℝ} (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {x:Configuration} (hx:∀i:Fin 4,‖x i-ReferenceMargins.reference u i‖<1/4096) :
    NeighborComparison.InitialMargins K 1 x := by
  obtain ⟨he,h₁,h₂,hP,hT⟩:=ReferenceMargins.reference_margins ha hK
    (fun t ht=>(hSource.1 t ht).2) (fun t ht=>(hSource.1 t ht).1)
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1
  rw [hSource.2.2.2.2.2.2.1] at he h₁ h₂ hP hT
  exact ReferenceMargins.nearby_initial_margins hK he h₁ h₂ hP hT hx

/-- The actual unit direction and its principal correction at a measured nearby
state. The correction is small relative to the retained matched rotation. -/
private theorem correction {u:ℝ→VortexState} {a K C₀:ℝ} (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {x:Configuration} (hx:‖x-ReferenceMargins.reference u‖<1/4096) :
    ‖ExitMap.exitDirection x‖=1 ∧
    ‖ExitMap.exitDirection x-1‖≤144*‖x-ReferenceMargins.reference u‖ ∧
    0<(ExitMap.exitDirection x).re ∧
    |Complex.arg (ExitMap.exitDirection x)|≤72*Real.pi*‖x-ReferenceMargins.reference u‖ := by
  have hn (i:Fin 4):‖x i-ReferenceMargins.reference u i‖<1/4096 :=
    (norm_le_pi_norm (x-ReferenceMargins.reference u) i).trans_lt hx
  have hMap:=source_map ha hK hSource
  have hRef (i:Fin 4):‖ReferenceMargins.reference u i-ReferenceMargins.reference u i‖<(1:ℝ)/4096 := by norm_num
  have hN:‖ExitMap.exitDirection x‖=1:=(hMap.2.1 x hn).2.2.2
  have hD:‖ExitMap.exitDirection x-1‖≤144*‖x-ReferenceMargins.reference u‖ := by
    simpa only [hMap.1] using hMap.2.2 x (ReferenceMargins.reference u) hn hRef
  have hsmall:‖ExitMap.exitDirection x-1‖<1 := lt_of_le_of_lt hD (by linarith only [hx])
  have hR:0<(ExitMap.exitDirection x).re := by
    have h:= (neg_le_abs (ExitMap.exitDirection x-1).re).trans (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re,Complex.one_re] at h
    linarith only [h,hsmall]
  refine ⟨hN,hD,hR,?_⟩
  exact (argument_bound hN hR).trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring))

/-- A single continuous real lift of the ACTUAL isolated section direction on
any continuous original-parameter family near the fixed source section. -/
private theorem real_lift {X:Type*} [TopologicalSpace X] {u:ℝ→VortexState} {a K C₀:ℝ}
    (ha:a<0) (hK:1024≤K) (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (x:X→Configuration) (hx:Continuous x) (hn:∀z,‖x z-ReferenceMargins.reference u‖<1/4096)
    (θRef:X→ℝ) (hθ:Continuous θRef) :
    ∃θActual:X→ℝ,Continuous θActual ∧ ∀z,
      ((Circle.exp (θActual z):Circle):Plane)=ExitMap.exitDirection (rotateConfiguration (Circle.exp (θRef z)) (x z)) ∧
      |θActual z-θRef z|≤72*Real.pi*‖x z-ReferenceMargins.reference u‖ ∧
      ‖ExitMap.exitDirection (rotateConfiguration (Circle.exp (θRef z)) (x z))-(Circle.exp (θRef z):Plane)‖≤
        144*‖x z-ReferenceMargins.reference u‖ := by
  let U:Set Configuration:={w|∀i:Fin 4,‖w i-ReferenceMargins.reference u i‖<1/4096}
  have hMap:=source_map ha hK hSource
  have hLip:LipschitzOnWith (144:NNReal) ExitMap.exitDirection U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [dist_eq_norm,NNReal.coe_ofNat] using hMap.2.2 y z hy hz
  have hNear (z:X):x z∈U := fun i=>(norm_le_pi_norm (x z-ReferenceMargins.reference u) i).trans_lt (hn z)
  have hExit:Continuous (fun z=>ExitMap.exitDirection (x z)):=hLip.continuousOn.comp_continuous hx hNear
  have hArg:Continuous (fun z=>Complex.arg (ExitMap.exitDirection (x z))) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (Complex.continuousAt_arg (Or.inl (correction ha hK hSource (hn z)).2.2.1 )).comp (f:=fun z:X=>ExitMap.exitDirection (x z)) hExit.continuousAt
  refine ⟨fun z=>θRef z+Complex.arg (ExitMap.exitDirection (x z)),hθ.add hArg,?_⟩
  intro z
  have hc:=correction ha hK hSource (hn z)
  let e:Circle:=⟨ExitMap.exitDirection (x z),mem_sphere_zero_iff_norm.mpr hc.1⟩
  have hExp:Circle.exp (θRef z+Complex.arg (ExitMap.exitDirection (x z)))=Circle.exp (θRef z)*e := by
    change Circle.exp (θRef z+Complex.arg (e:Plane))=_
    rw [Circle.exp_add,Circle.exp_arg]
  have hCov:=exitDirection_rotation hK (by norm_num : ‖(1:Plane)‖=1) (near_margins ha hK hSource (hNear z)) (Circle.exp (θRef z))
  refine ⟨?_,?_,?_⟩
  · rw [hExp,hCov]
    rfl
  · simpa only [add_sub_cancel_left] using hc.2.2.2
  · rw [hCov]
    change ‖(Circle.exp (θRef z):Plane)*ExitMap.exitDirection (x z)-(Circle.exp (θRef z):Plane)‖≤_
    have heq:(Circle.exp (θRef z):Plane)*ExitMap.exitDirection (x z)-(Circle.exp (θRef z):Plane)=
      (Circle.exp (θRef z):Plane)*(ExitMap.exitDirection (x z)-1) := by ring
    rw [heq]
    change ‖rotation (Circle.exp (θRef z)) (ExitMap.exitDirection (x z)-1)‖≤_
    rw [LinearIsometryEquiv.norm_map]
    exact hc.2.1

private theorem reference_midpoint_bounds {u:ℝ→VortexState} {a K C₀:ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {s:ℝ} (hs:0≤s) :
    ‖GeneralPairs.m₁ (SourceArcCenteredReference.reference 1 u s)‖≤3*(K+s) ∧
    ‖GeneralPairs.m₂ (SourceArcCenteredReference.reference 1 u s)‖≤3*(K+s) := by
  have ht:s∈Ioi a:=ha.trans_le hs
  have hp:=proposition22_central_pairs (hSource.1 s ht).2 (hSource.1 s ht).1
  have he:=OutgoingAsymptotics.time_estimates ha (by linarith : 16≤K)
    (fun t ht=>(hSource.1 t ht).2) (fun t ht=>(hSource.1 t ht).1)
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1 s hs
  have hBase:SourceArcCenteredReference.reference 1 u s=centralState (u s).1 (u s).2 := by
    funext i
    change (1:Plane)*_=_
    exact one_mul _
  have h₁:GeneralPairs.m₁ (SourceArcCenteredReference.reference 1 u s)=OutgoingAsymptotics.midpoint u s := by
    rw [hBase]
    exact hp.2.2.2.2.1
  have h₂:GeneralPairs.m₂ (SourceArcCenteredReference.reference 1 u s)=-OutgoingAsymptotics.midpoint u s := by
    rw [hBase]
    exact hp.2.2.2.2.2
  rw [h₁,h₂,norm_neg]
  exact ⟨he.2.2.2.1,he.2.2.2.1⟩

private theorem pair_rotation (p q:Circle) (x:Configuration) (i j:Fin 4) :
    ‖(rotateConfiguration p x i-rotateConfiguration p x j)-
      (rotateConfiguration q x i-rotateConfiguration q x j)‖=
      ‖(p:Plane)-(q:Plane)‖*‖x i-x j‖ := by
  change ‖(p:Plane)*x i-(p:Plane)*x j-((q:Plane)*x i-(q:Plane)*x j)‖=_
  rw [show (p:Plane)*x i-(p:Plane)*x j-((q:Plane)*x i-(q:Plane)*x j)=
    ((p:Plane)-(q:Plane))*(x i-x j) by ring,norm_mul]

private theorem midpoint_rotation (p q:Circle) (x:Configuration) (i j:Fin 4) :
    ‖(rotateConfiguration p x i+rotateConfiguration p x j)/2-
      (rotateConfiguration q x i+rotateConfiguration q x j)/2‖=
      ‖(p:Plane)-(q:Plane)‖*‖(x i+x j)/2‖ := by
  change ‖((p:Plane)*x i+(p:Plane)*x j)/2-((q:Plane)*x i+(q:Plane)*x j)/2‖=_
  rw [show ((p:Plane)*x i+(p:Plane)*x j)/2-((q:Plane)*x i+(q:Plane)*x j)/2=
    ((p:Plane)-(q:Plane))*((x i+x j)/2) by ring,norm_mul]

/-- The true source orbit gives the distinct pair and midpoint rotation costs.
Pair costs are uniform in age; midpoint costs retain the original K+s age. -/
theorem reference_rotation_cost {u:ℝ→VortexState} {a K C₀:ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p q:Circle) {s:ℝ} (hs:0≤s) :
    let zp:=SourceArcCenteredReference.reference p u s
    let zq:=SourceArcCenteredReference.reference q u s
    let d:=‖(p:Plane)-(q:Plane)‖
    ‖GeneralPairs.d₁ zp-GeneralPairs.d₁ zq‖≤(3/2)*d ∧
    ‖GeneralPairs.d₂ zp-GeneralPairs.d₂ zq‖≤(3/2)*d ∧
    ‖GeneralPairs.m₁ zp-GeneralPairs.m₁ zq‖≤3*(K+s)*d ∧
    ‖GeneralPairs.m₂ zp-GeneralPairs.m₂ zq‖≤3*(K+s)*d ∧
    ‖GeneralPairs.q zp-GeneralPairs.q zq‖≤6*(K+s)*d := by
  dsimp only
  have hB:=SourceOutgoingReferenceNorms.bounds ha (by linarith : 16≤K)
    (fun t ht=>(hSource.1 t ht).2) (fun t ht=>(hSource.1 t ht).1)
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1 (1:Circle) s hs
  have hM:=reference_midpoint_bounds ha hK hSource hs
  have hBase:SourceArcCenteredReference.reference 1 u s=centralState (u s).1 (u s).2 := by
    funext i
    change (1:Plane)*_=_
    exact one_mul _
  rw [hBase] at hB hM
  have hd:=norm_nonneg ((p:Plane)-(q:Plane))
  have h₁:‖GeneralPairs.d₁ (SourceArcCenteredReference.reference p u s)-
      GeneralPairs.d₁ (SourceArcCenteredReference.reference q u s)‖≤(3/2)*‖(p:Plane)-(q:Plane)‖ := by
    rw [GeneralPairs.d₁,GeneralPairs.d₁,SourceArcCenteredReference.reference,SourceArcCenteredReference.reference,pair_rotation]
    exact (mul_le_mul_of_nonneg_left hB.1.2 hd).trans_eq (mul_comm _ _)
  have h₂:‖GeneralPairs.d₂ (SourceArcCenteredReference.reference p u s)-
      GeneralPairs.d₂ (SourceArcCenteredReference.reference q u s)‖≤(3/2)*‖(p:Plane)-(q:Plane)‖ := by
    rw [GeneralPairs.d₂,GeneralPairs.d₂,SourceArcCenteredReference.reference,SourceArcCenteredReference.reference,pair_rotation]
    exact (mul_le_mul_of_nonneg_left hB.2.1.2 hd).trans_eq (mul_comm _ _)
  have h₃:‖GeneralPairs.m₁ (SourceArcCenteredReference.reference p u s)-
      GeneralPairs.m₁ (SourceArcCenteredReference.reference q u s)‖≤3*(K+s)*‖(p:Plane)-(q:Plane)‖ := by
    rw [GeneralPairs.m₁,GeneralPairs.m₁,SourceArcCenteredReference.reference,SourceArcCenteredReference.reference,midpoint_rotation]
    exact (mul_le_mul_of_nonneg_left hM.1 hd).trans_eq (mul_comm _ _)
  have h₄:‖GeneralPairs.m₂ (SourceArcCenteredReference.reference p u s)-
      GeneralPairs.m₂ (SourceArcCenteredReference.reference q u s)‖≤3*(K+s)*‖(p:Plane)-(q:Plane)‖ := by
    rw [GeneralPairs.m₂,GeneralPairs.m₂,SourceArcCenteredReference.reference,SourceArcCenteredReference.reference,midpoint_rotation]
    exact (mul_le_mul_of_nonneg_left hM.2 hd).trans_eq (mul_comm _ _)
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have he:GeneralPairs.q (SourceArcCenteredReference.reference p u s)-GeneralPairs.q (SourceArcCenteredReference.reference q u s)=
      (GeneralPairs.m₁ (SourceArcCenteredReference.reference p u s)-GeneralPairs.m₁ (SourceArcCenteredReference.reference q u s))-
      (GeneralPairs.m₂ (SourceArcCenteredReference.reference p u s)-GeneralPairs.m₂ (SourceArcCenteredReference.reference q u s)) := by
    unfold GeneralPairs.q
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))

private theorem rotation_norm (p:Circle) (x:Configuration) : ‖rotateConfiguration p x‖=‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    change ‖rotation p (x i)‖≤‖x‖
    rw [LinearIsometryEquiv.norm_map]
    exact norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (rotateConfiguration p x))).mpr
    intro i
    have h:=norm_le_pi_norm (rotateConfiguration p x) i
    change ‖rotation p (x i)‖≤_ at h
    rwa [LinearIsometryEquiv.norm_map] at h

private theorem rotation_inverse (p:Circle) (x:Configuration) :
    rotateConfiguration p (rotateConfiguration p⁻¹ x)=x := by
  funext i
  change (p:Plane)*(((p⁻¹:Circle):Plane)*x i)=x i
  rw [←mul_assoc]
  rw [←Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]

private theorem rotation_sub (p:Circle) (x y:Configuration) :
    rotateConfiguration p (x-y)=rotateConfiguration p x-rotateConfiguration p y := by
  funext i
  exact (rotation p).map_sub _ _

/-- Actual original tagged centroids, centered at their arithmetic mean, are
continuous at a continuously measured physical time, including its endpoints. -/
private theorem continuous_measured_state {X:Type*} [TopologicalSpace X]
    {q L B:ℝ} {N:ℕ} {hq0:1<q} (hq:3≤q)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e) (n:Fin (N+1))
    (ψ t:X→ℝ) (hψ:Continuous ψ) (ht:Continuous t)
    (ht0:∀x,0≤t x) (ht1:∀x,t x≤1) :
    Continuous (fun x:X=>
      let y:Configuration:=fun i:Fin 4=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
        (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x) n i (t x)))
      fun i:Fin 4=>y i-SourceRigidResidual.mean y) := by
  let tt:X→Icc (0:ℝ) 1:=fun x=>⟨t x,ht0 x,ht1 x⟩
  have htt:Continuous tt:=ht.subtype_mk _
  let y:X→Configuration:=fun x i=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L n) 1
    (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x) n i (t x)))
  have hBase:=OriginalJointTaggedConfiguration.continuous_centers (q:=q) (L:=L) (B:=B) (N:=N) (hq₀:=hq0) (e:=e) hq p v hTag n
  have hy:Continuous y:=Continuous.comp
    (g:=fun z:ℝ×Icc (0:ℝ) 1=>fun i:Fin 4=>CorrectedEnergyStatic.center
      (CanonicalSpatialRescaling.density (Scales.d q L n) 1 (TriggeredHierarchyFiniteTagDataC1.tag p v e z.1 n i z.2)))
    (f:=fun x:X=>(ψ x,tt x)) hBase (hψ.prodMk htt)
  have hm:Continuous (fun x:X=>SourceRigidResidual.mean (y x)) := by
    unfold SourceRigidResidual.mean Vortex.centroid
    exact (((((continuous_apply 0).comp hy).add ((continuous_apply 1).comp hy)).add
      ((continuous_apply 2).comp hy)).add ((continuous_apply 3).comp hy)).div_const _
  have hCentered:Continuous (fun x:X=>fun i:Fin 4=>y x i-SourceRigidResidual.mean (y x)) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp hy).sub hm
  exact hCentered

/-- The continuous lift is for the actual configuration supplied by the
original measured centroids. De-rotation is used only to evaluate the fixed
source neighborhood; the resulting unit vector is the actual ExitMap. -/
theorem lift_actual_family {X:Type*} [TopologicalSpace X]
    {u:ℝ→VortexState} {a K C₀:ℝ} (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (y:X→Configuration) (hy:Continuous y) (θRef:X→ℝ) (hθ:Continuous θRef)
    (hNear:∀x,‖y x-SourceArcCenteredReference.reference (Circle.exp (θRef x)) u 0‖<1/4096) :
    ∃θActual:X→ℝ,Continuous θActual ∧∀x,
      (Circle.exp (θActual x):Plane)=ExitMap.exitDirection (y x) ∧
      |θActual x-θRef x|≤72*Real.pi*‖y x-SourceArcCenteredReference.reference (Circle.exp (θRef x)) u 0‖ ∧
      ‖ExitMap.exitDirection (y x)-(Circle.exp (θRef x):Plane)‖≤
        144*‖y x-SourceArcCenteredReference.reference (Circle.exp (θRef x)) u 0‖ := by
  let x:X→Configuration:=fun z=>rotateConfiguration (Circle.exp (θRef z))⁻¹ (y z)
  have hx:Continuous x := by
    apply continuous_pi
    intro i
    change Continuous (fun z=>(↑((Circle.exp (θRef z))⁻¹):Plane)*(y z i))
    exact (continuous_subtype_val.comp ((Circle.exp.continuous.comp hθ).inv)).mul ((continuous_apply i).comp hy)
  have hEq (z:X):‖x z-ReferenceMargins.reference u‖=
      ‖y z-SourceArcCenteredReference.reference (Circle.exp (θRef z)) u 0‖ := by
    have hId:rotateConfiguration (Circle.exp (θRef z)) (x z)=y z:=rotation_inverse _ _
    have hRef:rotateConfiguration (Circle.exp (θRef z)) (ReferenceMargins.reference u)=
        SourceArcCenteredReference.reference (Circle.exp (θRef z)) u 0:=rfl
    rw [←hId,←hRef,←rotation_sub,rotation_norm]
  obtain ⟨θ,hCont,hRows⟩:=real_lift ha hK hSource x hx (fun z=>(hEq z).trans_lt (hNear z)) θRef hθ
  refine ⟨θ,hCont,?_⟩
  intro z
  have h:=hRows z
  rw [rotation_inverse] at h
  simpa only [hEq z] using h

private theorem reference_at_section {uRef u:ℝ→VortexState} {Ta:ℝ} {Q:Circle}
    (hMatch:rotateState Q (u 0)=uRef Ta) (p:Circle) :
    SourceArcCenteredReference.reference p uRef Ta=SourceArcCenteredReference.reference (p*Q) u 0 := by
  rw [SourceArcCenteredReference.reference,←hMatch]
  funext i
  fin_cases i <;> simp [SourceArcCenteredReference.reference,rotateState,rotateConfiguration,
    centralState,CenteredGeometry.points,rotation_apply]

/-- At the SAME measured root of FullArcData, the auxiliary direction is
computed from its actual centered centroids. Its error is paid by the literal
old max allowance, not introduced as an extra direction hypothesis. -/
theorem at_full_arc
    {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta phase sout a C₀:ℝ} {N k:ℕ}
    {uRef u:ℝ→VortexState} {Q:Circle} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hMatch:rotateState Q (u 0)=uRef Ta)
    (hArc:OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target T ta phase uRef u Q N k Ω μ)
    (hTarget:target<1/1024) (hs:sout∈Icc (0:ℝ) (Ta+b))
    (hRoot:OriginalMeasuredSectionContinuity.measuredRadius q L ta (k+1) (μ (k+1)) sout=8*K^2) :
    let ν:=SourceNormalizationExteriorC1.components ta (Scales.tau q L (k+1)) (Scales.d q L (k+1)) (μ (k+1))
    let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
    let p:=Circle.exp (phase-0)*Q
    let Δ:=OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ
    let E:=max ((Scales.eta q L (k+1))^2) (4*(Cstate*Δ))
    ∃eActual:Circle,(eActual:Plane)=ExitMap.exitDirection (Yc sout) ∧
      ‖(eActual:Plane)-(p:Plane)‖≤144*(Cstate*Δ) ∧
      ∃θActual:ℝ,Circle.exp θActual=eActual ∧
        |θActual-Complex.arg (p:Plane)|≤72*Real.pi*(Cstate*Δ) ∧
        ‖Yc sout-SourceArcCenteredReference.reference eActual u 0‖≤
          Cstate*Δ+144*(Cstate*Δ)*‖ReferenceMargins.reference u‖ ∧ E≤target := by
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components ta (Scales.tau q L (k+1)) (Scales.d q L (k+1)) (μ (k+1))
  let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
  let p:=Circle.exp (phase-0)*Q
  let Δ:=OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ
  obtain ⟨s,_,_,_,hUnique,_,hNear,hE,_⟩:=hArc.2.2
  have he:sout=s:=hUnique sout hs hRoot
  rw [←he] at hNear
  change ‖Yc sout-SourceArcCenteredReference.reference (Circle.exp (phase-0)) uRef Ta‖≤Cstate*Δ at hNear
  rw [reference_at_section hMatch] at hNear
  let x:=rotateConfiguration p⁻¹ (Yc sout)
  have hxId:rotateConfiguration p x=Yc sout:=rotation_inverse _ _
  have hNorm:‖x-ReferenceMargins.reference u‖=‖Yc sout-SourceArcCenteredReference.reference p u 0‖ := by
    rw [←hxId]
    change _=‖rotateConfiguration p x-rotateConfiguration p (ReferenceMargins.reference u)‖
    rw [←rotation_sub,rotation_norm]
  have hSmall:Cstate*Δ<1/4096 := by
    have hBound:(4*(Cstate*Δ))≤target:=(le_max_right _ _).trans hE
    linarith only [hBound,hTarget]
  have hx:‖x-ReferenceMargins.reference u‖<1/4096:=hNorm.trans_lt (hNear.trans_lt hSmall)
  have hCor:=correction ha hK hSource hx
  let e:Circle:=⟨ExitMap.exitDirection x,mem_sphere_zero_iff_norm.mpr hCor.1⟩
  let eActual:=p*e
  have hD:‖(eActual:Plane)-(p:Plane)‖≤144*(Cstate*Δ) := by
    change ‖(p:Plane)*(e:Plane)-(p:Plane)‖≤_
    rw [show (p:Plane)*(e:Plane)-(p:Plane)=(p:Plane)*((e:Plane)-1) by ring]
    change ‖rotation p (ExitMap.exitDirection x-1)‖≤_
    rw [LinearIsometryEquiv.norm_map]
    exact hCor.2.1.trans (mul_le_mul_of_nonneg_left (hNorm.trans_le hNear) (by norm_num))
  have hActual:(eActual:Plane)=ExitMap.exitDirection (Yc sout) := by
    rw [←hxId,exitDirection_rotation hK (by norm_num : ‖(1:Plane)‖=1)
      (near_margins ha hK hSource (fun i=>(norm_le_pi_norm (x-ReferenceMargins.reference u) i).trans_lt hx))]
    rfl
  refine ⟨eActual,hActual,hD,Complex.arg (p:Plane)+Complex.arg (e:Plane),?_,?_,?_,hE⟩
  · rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg]
  · change |Complex.arg (p:Plane)+Complex.arg (e:Plane)-Complex.arg (p:Plane)|≤72*Real.pi*(Cstate*Δ)
    simpa only [add_sub_cancel_left] using hCor.2.2.2.trans
      (mul_le_mul_of_nonneg_left (hNorm.trans_le hNear) (by positivity))
  · have hMatch0:‖Yc sout-rotateConfiguration p (ReferenceMargins.reference u)‖≤Cstate*Δ:=hNear
    have hFinal:=matched_error (q:=eActual) hMatch0
    rw [norm_sub_rev (p:Plane) (eActual:Plane)] at hFinal
    exact hFinal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))

private theorem midpoint_ac {f g:ℝ→Plane} {S:ℝ}
    (hf:AbsolutelyContinuousOnInterval f 0 S) (hg:AbsolutelyContinuousOnInterval g 0 S) :
    AbsolutelyContinuousOnInterval (fun s=>(f s+g s)/2) 0 S := by
  have hh:=(hf.add hg).const_smul (1/2:ℝ)
  have he:(fun s=>(1/2:ℝ) • (f s+g s))=(fun s=>(f s+g s)/2) := by
    funext s
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact one_div_mul_eq_div _ _
  change AbsolutelyContinuousOnInterval (fun s=>(1/2:ℝ) • (f s+g s)) 0 S at hh
  rw [he] at hh
  exact hh

private theorem reference_regular {u:ℝ→VortexState} {a S:ℝ} (ha:a<0) (hS:0≤S)
    (hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) (p:Circle) :
    let z:=SourceArcCenteredReference.reference p u
    ∀f∈({fun s=>GeneralPairs.d₁ (z s),fun s=>GeneralPairs.d₂ (z s),
      fun s=>GeneralPairs.m₁ (z s),fun s=>GeneralPairs.m₂ (z s)}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧∀s∈Ioo (0:ℝ) S,DifferentiableAt ℝ f s := by
  dsimp only
  let z:=SourceArcCenteredReference.reference p u
  have hac:=SourceArcTrajectoryComparison.reference_ac ha hS u (fun t ht=>(hu t ht).2) (fun t ht=>(hu t ht).1) p
  have hd (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4):DifferentiableAt ℝ (fun t=>z t i) s := by
    have hj:=SourceArcCenteredReference.properties p (hu s (ha.trans hs.1)).2 (hu s (ha.trans hs.1)).1
    exact ((ContinuousLinearMap.proj i:Configuration→L[ℝ]Plane).hasFDerivAt.comp_hasDerivAt s hj.2.2).differentiableAt
  intro f hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨(hac 0).sub (hac 2),fun s hs=>(hd s hs 0).sub (hd s hs 2)⟩
  · exact ⟨(hac 1).sub (hac 3),fun s hs=>(hd s hs 1).sub (hd s hs 3)⟩
  · exact ⟨midpoint_ac (hac 0) (hac 2),fun s hs=>((hd s hs 0).add (hd s hs 2)).div_const _⟩
  · exact ⟨midpoint_ac (hac 1) (hac 3),fun s hs=>((hd s hs 1).add (hd s hs 3)).div_const _⟩

private theorem error_change {f g h:ℝ→Plane} {S:ℝ}
    (hf:AbsolutelyContinuousOnInterval f 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s)
    (hg:AbsolutelyContinuousOnInterval g 0 S ∧∀s∈Ioo (0:ℝ) S,DifferentiableAt ℝ g s)
    (hh:AbsolutelyContinuousOnInterval h 0 S ∧∀s∈Ioo (0:ℝ) S,DifferentiableAt ℝ h s) :
    AbsolutelyContinuousOnInterval (fun s=>f s+g s-h s) 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt (fun t=>f t+g t-h t) (deriv (fun t=>f t+g t-h t) s) s := by
  exact ⟨(hf.1.add hg.1).sub hh.1,fun s hs=>(((hf.2 s hs).differentiableAt.add (hg.2 s hs)).sub (hh.2 s hs)).hasDerivAt⟩

private theorem rotation_allowance {K C s d:ℝ} (hK:1≤K) (hC:1≤C) (hs:0≤s) (hd:0≤d) :
    3*d≤C*(12*(K+1)*d) ∧
    6*(K+s)*d≤C*(12*(K+1)*d*(1+s)) ∧
    6*(K+s)*d≤C*(12*(K+1)*d)*(K+s) := by
  have hC0:0≤C:=zero_le_one.trans hC
  have hK0:0≤K:=zero_le_one.trans hK
  have hA:6≤C*(12*(K+1)) := by
    have h:=mul_le_mul_of_nonneg_right hC (by linarith : 0≤12*(K+1))
    nlinarith only [h,hK]
  have hKs:K+s≤(K+1)*(1+s) := by nlinarith only [mul_nonneg hK0 hs]
  refine ⟨?_,?_,?_⟩
  · have h:=mul_le_mul_of_nonneg_right (show 3≤C*(12*(K+1)) by linarith only [hA]) hd
    nlinarith only [h]
  · calc
      6*(K+s)*d≤6*((K+1)*(1+s))*d:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKs (by norm_num)) hd
      _≤(12*C)*((K+1)*(1+s))*d:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC] : (6:ℝ)≤12*C) (by positivity)) hd
      _=C*(12*(K+1)*d*(1+s)):=by ring
  · have h:=mul_le_mul_of_nonneg_right hA (mul_nonneg (add_nonneg hK0 hs) hd)
    nlinarith only [h]

/-- Re-rotate the proved outgoing packet without changing either matching
potential, Cpair, Cgrowth, the actual labels, or any clock. The additional
allowance pays pair, midpoint and q errors on the whole original [0,S]. -/
theorem rerotate_outgoing
    {q L T tin S rn ap Rp Cp Cg K E a C₀:ℝ} {N n:ℕ}
    {u:ℝ→VortexState} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (ha:a<0) (hK:1024≤K) (hS:0≤S) (hCg:1≤Cg)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (p qrot:Circle)
    (hOld:MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rp Cp Cg K E N n Ω μ u p) :
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rp Cp Cg K
      (E+12*(K+1)*‖(p:Plane)-(qrot:Plane)‖) N n Ω μ u qrot := by
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let cn:=fun s=>d⁻¹ • CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L n) (μ n) tin
    (SourceNormalizationJetsC1.time tin τ s)
  let zp:=SourceArcCenteredReference.reference p u
  let zq:=SourceArcCenteredReference.reference qrot u
  let dp₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (zp s)
  let dp₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (zp s)
  let mp₁:=fun s=>GeneralPairs.m₁ (y s)-cn s-GeneralPairs.m₁ (zp s)
  let mp₂:=fun s=>GeneralPairs.m₂ (y s)-cn s-GeneralPairs.m₂ (zp s)
  let dq₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (zq s)
  let dq₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (zq s)
  let mq₁:=fun s=>GeneralPairs.m₁ (y s)-cn s-GeneralPairs.m₁ (zq s)
  let mq₂:=fun s=>GeneralPairs.m₂ (y s)-cn s-GeneralPairs.m₂ (zq s)
  rcases hOld with ⟨P02,B02,P13,B13,hP02,hP13,hFour,hMd,hSmall,hMom,hReg,hEv,hEm,hNonneg,hGrowth,hQ,hImpulse⟩
  have hp:=reference_regular ha hS hSource.1 p
  have hq:=reference_regular ha hS hSource.1 qrot
  have hr1:AbsolutelyContinuousOnInterval dq₁ 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt dq₁ (deriv dq₁ s) s := by
    have hh:=error_change
      (hReg dp₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl))
      (hp (fun s=>GeneralPairs.d₁ (zp s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl))
      (hq (fun s=>GeneralPairs.d₁ (zq s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inl rfl))
    have he:(fun s=>dp₁ s+GeneralPairs.d₁ (zp s)-GeneralPairs.d₁ (zq s))=dq₁ := by
      funext s
      dsimp only [dp₁,dq₁]
      abel
    rw [he] at hh
    exact hh
  have hr2:AbsolutelyContinuousOnInterval dq₂ 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt dq₂ (deriv dq₂ s) s := by
    have hh:=error_change
      (hReg dp₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl)))
      (hp (fun s=>GeneralPairs.d₂ (zp s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl)))
      (hq (fun s=>GeneralPairs.d₂ (zq s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inl rfl)))
    have he:(fun s=>dp₂ s+GeneralPairs.d₂ (zp s)-GeneralPairs.d₂ (zq s))=dq₂ := by
      funext s
      dsimp only [dp₂,dq₂]
      abel
    rw [he] at hh
    exact hh
  have hr3:AbsolutelyContinuousOnInterval mq₁ 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt mq₁ (deriv mq₁ s) s := by
    have hh:=error_change
      (hReg mp₁ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl))))
      (hp (fun s=>GeneralPairs.m₁ (zp s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl))))
      (hq (fun s=>GeneralPairs.m₁ (zq s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inl rfl))))
    have he:(fun s=>mp₁ s+GeneralPairs.m₁ (zp s)-GeneralPairs.m₁ (zq s))=mq₁ := by
      funext s
      dsimp only [mp₁,mq₁]
      abel
    rw [he] at hh
    exact hh
  have hr4:AbsolutelyContinuousOnInterval mq₂ 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt mq₂ (deriv mq₂ s) s := by
    have hh:=error_change
      (hReg mp₂ (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl))))
      (hp (fun s=>GeneralPairs.m₂ (zp s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl))))
      (hq (fun s=>GeneralPairs.m₂ (zq s)) (by simp only [mem_insert_iff,mem_singleton_iff];exact Or.inr (Or.inr (Or.inr rfl))))
    have he:(fun s=>mp₂ s+GeneralPairs.m₂ (zp s)-GeneralPairs.m₂ (zq s))=mq₂ := by
      funext s
      dsimp only [mp₂,mq₂]
      abel
    rw [he] at hh
    exact hh
  have hRegNew (f:ℝ→Plane) (hf:f∈({dq₁,dq₂,mq₁,mq₂}:Set (ℝ→Plane))) :
      AbsolutelyContinuousOnInterval f 0 S ∧∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  have hEvNew:= (LogDistanceAC.absolutelyContinuous_norm hr1.1).add (LogDistanceAC.absolutelyContinuous_norm hr2.1)
  have hEmNew:= (LogDistanceAC.absolutelyContinuous_norm hr3.1).add (LogDistanceAC.absolutelyContinuous_norm hr4.1)
  refine ⟨P02,B02,P13,B13,hP02,hP13,hFour,hMd,hSmall,hMom,hRegNew,hEvNew,hEmNew,
    fun s=>⟨add_nonneg (norm_nonneg _) (norm_nonneg _),add_nonneg (norm_nonneg _) (norm_nonneg _)⟩,?_,?_,hImpulse⟩
  · intro s hs
    have hc:=reference_rotation_cost ha hK hSource p qrot hs.1
    have hv:‖dq₁ s‖+‖dq₂ s‖≤‖dp₁ s‖+‖dp₂ s‖+3*‖(p:Plane)-(qrot:Plane)‖ := by
      have h₁:‖dq₁ s‖≤‖dp₁ s‖+(3/2)*‖(p:Plane)-(qrot:Plane)‖:=
        (norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.d₁ (y s)) (GeneralPairs.d₁ (zp s)) (GeneralPairs.d₁ (zq s))).trans
          (add_le_add le_rfl hc.1)
      have h₂:‖dq₂ s‖≤‖dp₂ s‖+(3/2)*‖(p:Plane)-(qrot:Plane)‖:=
        (norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.d₂ (y s)) (GeneralPairs.d₂ (zp s)) (GeneralPairs.d₂ (zq s))).trans
          (add_le_add le_rfl hc.2.1)
      linarith only [h₁,h₂]
    have hm:‖mq₁ s‖+‖mq₂ s‖≤‖mp₁ s‖+‖mp₂ s‖+6*(K+s)*‖(p:Plane)-(qrot:Plane)‖ := by
      have h₁:‖mq₁ s‖≤‖mp₁ s‖+3*(K+s)*‖(p:Plane)-(qrot:Plane)‖:=
        (norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.m₁ (y s)-cn s) (GeneralPairs.m₁ (zp s)) (GeneralPairs.m₁ (zq s))).trans
          (add_le_add le_rfl hc.2.2.1)
      have h₂:‖mq₂ s‖≤‖mp₂ s‖+3*(K+s)*‖(p:Plane)-(qrot:Plane)‖:=
        (norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.m₂ (y s)-cn s) (GeneralPairs.m₂ (zp s)) (GeneralPairs.m₂ (zq s))).trans
          (add_le_add le_rfl hc.2.2.2.1)
      linarith only [h₁,h₂]
    have hPaid:=rotation_allowance (by linarith : 1≤K) hCg hs.1 (norm_nonneg ((p:Plane)-(qrot:Plane)))
    have hG:=hGrowth s hs
    constructor
    · nlinarith only [hv,hG.1,hPaid.1]
    · nlinarith only [hm,hG.2,hPaid.2.1]
  · intro s hs
    refine ⟨?_,(hQ s hs).2⟩
    have hCost:=reference_rotation_cost ha hK hSource p qrot hs.1
    have hDiff:=norm_sub_le_norm_sub_add_norm_sub (GeneralPairs.q (y s)) (GeneralPairs.q (zp s)) (GeneralPairs.q (zq s))
    have hPaid:=rotation_allowance (by linarith : 1≤K) hCg hs.1 (norm_nonneg ((p:Plane)-(qrot:Plane)))
    have hOldQ:=(hQ s hs).1
    nlinarith only [hDiff,hOldQ,hCost.2.2.2.2,hPaid.2.2]

private theorem midpoint_rotation_value (p:Circle) (x:Configuration) :
    GeneralPairs.m₁ (rotateConfiguration p x)=rotation p (GeneralPairs.m₁ x) := by
  change ((p:Plane)*x 0+(p:Plane)*x 2)/2=(p:Plane)*((x 0+x 2)/2)
  ring

/-- The ACTUAL auxiliary orbit at the rotated measured state exists for all
forward times and its genuine limiting velocity is nonzero. Thus the unit
exit vector is its scattering direction, including in the lab frame. -/
theorem auxiliary_orbit {u:ℝ→VortexState} {a K C₀:ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    {x:Configuration} (hx:‖x-ReferenceMargins.reference u‖<1/4096) (p:Circle) :
    ExitMap.IsForwardOrbit (rotateConfiguration p x) (ExitMap.selectedOrbit (rotateConfiguration p x)) ∧
    NeighborScattering.velocity₁ (ExitMap.selectedOrbit (rotateConfiguration p x))≠0 ∧
    Tendsto (fun t=>GeneralPairs.m₁ (ConfigurationField.field (ExitMap.selectedOrbit (rotateConfiguration p x) t))) atTop
      (𝓝 (NeighborScattering.velocity₁ (ExitMap.selectedOrbit (rotateConfiguration p x)))) ∧
    ‖ExitMap.exitDirection (rotateConfiguration p x)‖=1 := by
  have hn:∀i:Fin 4,‖x i-ReferenceMargins.reference u i‖<1/4096:=
    fun i=>(norm_le_pi_norm (x-ReferenceMargins.reference u) i).trans_lt hx
  have hM:=near_margins ha hK hSource hn
  have hRot:=rotation_data hK (by norm_num : ‖(1:Plane)‖=1) hM p
  have hBase:=((source_map ha hK hSource).2.1 x hn).2
  refine ⟨hRot.1,?_,?_,?_⟩
  · rw [hRot.2.2]
    exact fun h=>hBase.1 ((rotation p).injective (h.trans (rotation p).map_zero.symm))
  · rw [hRot.2.2]
    have hLim:=((rotation p).continuous.tendsto _).comp hBase.2.1
    apply hLim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hRot.2.1 t ht,field_rotation,midpoint_rotation_value]
    rfl
  · rw [exitDirection_rotation hK (by norm_num : ‖(1:Plane)‖=1) hM p,LinearIsometryEquiv.norm_map]
    exact hBase.2.2

/-- Fixed K is chosen first. Paying this explicit smaller reference target
absorbs the true measured-direction change into the final admission target. -/
theorem paid_target {K E discrepancy rotationDistance target:ℝ} (hK:1≤K)
    (hError:4*discrepancy≤E) (hRotation:rotationDistance≤144*discrepancy)
    (hTarget:E≤target/(1+432*(K+1))) :
    E+12*(K+1)*rotationDistance≤target := by
  have hDen:0<1+432*(K+1):=by linarith only [hK]
  have hPaid:= (le_div_iff₀ hDen).mp hTarget
  have hR:rotationDistance≤36*E:=by linarith only [hError,hRotation]
  have h:12*(K+1)*rotationDistance≤12*(K+1)*(36*E):=
    mul_le_mul_of_nonneg_left hR (by linarith only [hK])
  nlinarith only [h,hPaid]

/-- The canonical isolated source with this one fixed rotation has exactly
that genuine outgoing direction. Its original ODE is retained. -/
theorem canonical_direction {u:ℝ→VortexState} {a K C₀:ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u) (p:Circle) :
    OutgoingAsymptotics.outDirection (rotateOrbit p u)=(p:Plane) ∧
      ∀t∈Ioi a,rotateOrbit p u t∈Vortex.collisionFree ∧
        HasDerivAt (rotateOrbit p u) (isolatedField (rotateOrbit p u t)) t := by
  have hAsym:=OutgoingAsymptotics.vector_asymptotics ha (by linarith : 16≤K)
    (fun t ht=>(hSource.1 t ht).2) (fun t ht=>(hSource.1 t ht).1)
    hSource.2.1 hSource.2.2.1 hSource.2.2.2.1 hSource.2.2.2.2.1 hSource.2.2.2.2.2.1
  refine ⟨?_,fun t ht=>⟨collisionFree_rotation p (hSource.1 t ht).1,hasDerivAt_rotateOrbit p (hSource.1 t ht).2⟩⟩
  rw [outDirection_rotation p u hAsym.1,hSource.2.2.2.2.2.2.1]
  change (p:Plane)*1=(p:Plane)
  exact mul_one _

private theorem full_age_restrict {T q L δ Tplus Cgeometry K ta sout S U:ℝ} {N k:ℕ}
    {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hUS:U≤S)
    (h:TriggeredOutgoingFullAgeImpulseHelper.FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ) :
    TriggeredOutgoingFullAgeImpulseHelper.FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout U N k Ω μ := by
  have hi:Icc (0:ℝ) U⊆Icc 0 S:=Icc_subset_Icc le_rfl hUS
  exact ⟨h.1,fun σ hσ=>h.2.1 σ (hi hσ),⟨h.2.2.1.1,fun σ hσ=>h.2.2.1.2 σ (hi hσ)⟩,
    fun σ hσ=>h.2.2.2 σ (hi hσ)⟩

/-- The actual auxiliary measured direction supplies the whole outgoing
packet with the SAME Cpair/Cgrowth, original physical entry and full age.
The old FullArcData is retained first. Zero duration is obtained from its
positive containing outgoing interval, without restarting the history. -/
theorem on_full_arc
    {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta phase sout a C₀:ℝ} {N k:ℕ}
    {uRef u:ℝ→VortexState} {Q:Circle} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (ha:a<0) (hK:1024≤K) (hCg:1≤Cg)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hMatch:rotateState Q (u 0)=uRef Ta)
    (hArc:OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target T ta phase uRef u Q N k Ω μ)
    (hTarget:target<1/1024) (hFull:Ta+b<Tplus)
    (hEnd:ta+Scales.tau q L (k+1)*Tplus≤T)
    (hs:sout∈Icc (0:ℝ) (Ta+b))
    (hRoot:OriginalMeasuredSectionContinuity.measuredRadius q L ta (k+1) (μ (k+1)) sout=8*K^2) :
    OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target T ta phase uRef u Q N k Ω μ ∧
    let τ:=Scales.tau q L (k+1)
    let ν:=SourceNormalizationExteriorC1.components ta τ (Scales.d q L (k+1)) (μ (k+1))
    let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
    let p:=Circle.exp (phase-0)*Q
    let Δ:=OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ
    let E:=max ((Scales.eta q L (k+1))^2) (4*(Cstate*Δ))
    ∃eActual:Circle,(eActual:Plane)=ExitMap.exitDirection (Yc sout) ∧
      ‖(eActual:Plane)-(p:Plane)‖≤144*(Cstate*Δ) ∧
      ∃θActual:ℝ,Circle.exp θActual=eActual ∧
        |θActual-Complex.arg (p:Plane)|≤72*Real.pi*(Cstate*Δ) ∧
        ‖Yc sout-SourceArcCenteredReference.reference eActual u 0‖≤
          Cstate*Δ+144*(Cstate*Δ)*‖ReferenceMargins.reference u‖ ∧ E≤target ∧
        ∀S≥0,SourceNormalizationJetsC1.time ta τ sout+τ*S≤T →
          MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T (SourceNormalizationJetsC1.time ta τ sout) S rn ap Rp Cp Cg K
            (E+12*(K+1)*‖(p:Plane)-(eActual:Plane)‖) N (k+1) Ω μ u eActual ∧
          TriggeredOutgoingFullAgeImpulseHelper.FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ := by
  refine ⟨hArc,?_⟩
  dsimp only
  let τ:=Scales.tau q L (k+1)
  let Δ:=OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ
  let E:=max ((Scales.eta q L (k+1))^2) (4*(Cstate*Δ))
  let p:=Circle.exp (phase-0)*Q
  let te:=SourceNormalizationJetsC1.time ta τ sout
  obtain ⟨eActual,he,hD,θ,hθ,hAngle,hMatchActual,hE⟩:=at_full_arc ha hK hSource hMatch hArc hTarget hs hRoot
  refine ⟨eActual,he,hD,θ,hθ,hAngle,hMatchActual,hE,?_⟩
  obtain ⟨s,hss,_,_,hUnique,_,_,_,_,hOut⟩:=hArc.2.2
  have hEq:sout=s:=hUnique sout hs hRoot
  rw [←hEq] at hOut hss
  have hMul:=mul_lt_mul_of_pos_left (hss.2.trans hFull) (Scales.tau_pos q L (k+1))
  have hte:te<T:=by dsimp only [te,SourceNormalizationJetsC1.time];linarith only [hMul,hEnd]
  have hE0:0≤E:=(sq_nonneg (Scales.eta q L (k+1))).trans (le_max_left _ _)
  have hOld (S:ℝ) (hS:0≤S) (hEndS:te+τ*S≤T) :
      MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T te S rn ap Rp Cp Cg K E N (k+1) Ω μ u p ∧
      TriggeredOutgoingFullAgeImpulseHelper.FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k Ω μ := by
    by_cases hPos:0<S
    · exact hOut S hPos hEndS
    · have hZero:S=0:=le_antisymm (le_of_not_gt hPos) hS
      subst S
      let R:=(T-te)/τ
      have hτ:0<τ:=Scales.tau_pos q L (k+1)
      have hR:0<R:=div_pos (sub_pos.mpr hte) hτ
      have hEndR:te+τ*R≤T:=by dsimp only [R];field_simp;linarith
      have hRPacket:=hOut R hR hEndR
      refine ⟨OutgoingStageRestriction.restrict_stage (le_refl 0) hR.le (le_refl T) (by simpa only [mul_zero,add_zero] using hte.le)
        (by linarith : 1≤K) (zero_le_one.trans hCg) hE0 (fun _ _=>rfl) hRPacket.1,
        full_age_restrict hR.le hRPacket.2⟩
  intro S hS hEndS
  have hPacket:=hOld S hS hEndS
  exact ⟨rerotate_outgoing ha hK hS hCg hSource p eActual hPacket.1,hPacket.2⟩

/-- ONE continuous real lift on the original angular family at its SAME
measured roots. Joint centroid continuity comes from the actual transported
tags; the source neighborhood and quantitative correction come from FullArcData.
No separate actual-state continuity or angle certificate is an input. -/
theorem on_original_sections {X:Type*} [TopologicalSpace X]
    {q L B Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target a C₀:ℝ} {N k:ℕ} {hq0:1<q}
    (hq:3≤q) (hk:k+1≤N)
    (p:QuietHierarchyEulerParameterFamily.Parameters q L B N) (v:VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (hTag:TriggeredHierarchyEulerParameterFamily.TagData p v e)
    {uRef u:ℝ→VortexState} {Q:Circle} (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (hMatch:rotateState Q (u 0)=uRef Ta)
    (ψ ta phase sout T:X→ℝ) (hψ:Continuous ψ) (hta:Continuous ta)
    (hphase:Continuous phase) (hsout:Continuous sout)
    (hTime0:∀x,0≤SourceNormalizationJetsC1.time (ta x) (Scales.tau q L (k+1)) (sout x))
    (hTime1:∀x,SourceNormalizationJetsC1.time (ta x) (Scales.tau q L (k+1)) (sout x)≤1)
    (hArc:∀x,OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target (T x) (ta x) (phase x) uRef u Q N k (e (ψ x)).vorticity
        (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)))
    (hTarget:target<1/1024) (hs:∀x,sout x∈Icc (0:ℝ) (Ta+b))
    (hRoot:∀x,OriginalMeasuredSectionContinuity.measuredRadius q L (ta x) (k+1)
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x) (k+1)) (sout x)=8*K^2) :
    ∃θActual:X→ℝ,Continuous θActual ∧∀x,
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x)
      let ν:=SourceNormalizationExteriorC1.components (ta x) (Scales.tau q L (k+1)) (Scales.d q L (k+1)) (μ (k+1))
      let Yc:=fun s i=>ClusterCorrectedTransport.centers ν i s-SourceRigidResidual.mean (fun j=>ClusterCorrectedTransport.centers ν j s)
      let Δ:=OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C (ta x) (phase x) uRef (k+1) μ
      (Circle.exp (θActual x):Plane)=ExitMap.exitDirection (Yc (sout x)) ∧
      |θActual x-(phase x+Complex.arg (Q:Plane))|≤72*Real.pi*(Cstate*Δ) ∧
      ‖ExitMap.exitDirection (Yc (sout x))-(Circle.exp (phase x)*Q:Circle)‖≤144*(Cstate*Δ) := by
  let τ:=Scales.tau q L (k+1)
  let t:X→ℝ:=fun x=>SourceNormalizationJetsC1.time (ta x) τ (sout x)
  have ht:Continuous t:=hta.add (continuous_const.mul hsout)
  let y:X→Configuration:=fun x=>
    let z:=fun i:Fin 4=>CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L (k+1)) 1
      (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x) (k+1) i (t x)))
    fun i=>z i-SourceRigidResidual.mean z
  have hy:Continuous y:=continuous_measured_state (q:=q) (L:=L) (B:=B) (N:=N) (hq0:=hq0)
    hq p v hTag ⟨k+1,Nat.lt_succ_of_le hk⟩ ψ t hψ ht hTime0 hTime1
  let θRef:X→ℝ:=fun x=>phase x+Complex.arg (Q:Plane)
  have hθ:Continuous θRef:=hphase.add continuous_const
  have hRot (x:X):Circle.exp (θRef x)=Circle.exp (phase x-0)*Q := by
    dsimp only [θRef]
    rw [Circle.exp_add,Circle.exp_arg,sub_zero]
  let Δ:X→ℝ:=fun x=>OriginalMeasuredDirection.arcError q L Tplus cstar Cgeometry CArc C (ta x) (phase x) uRef (k+1)
    (TriggeredHierarchyFiniteTagDataC1.tag p v e (ψ x))
  have hNear (x:X):‖y x-SourceArcCenteredReference.reference (Circle.exp (θRef x)) u 0‖≤Cstate*Δ x := by
    obtain ⟨s,_,_,_,hUnique,_,hState,_,_⟩:=(hArc x).2.2
    have hEq:sout x=s:=hUnique (sout x) (hs x) (hRoot x)
    rw [←hEq] at hState
    rw [hRot,←reference_at_section hMatch]
    exact hState
  have hSmall (x:X):Cstate*Δ x<1/4096 := by
    obtain ⟨_,_,_,_,_,_,_,hE,_⟩:=(hArc x).2.2
    have hB:4*(Cstate*Δ x)≤target:=(le_max_right _ _).trans hE
    linarith only [hB,hTarget]
  obtain ⟨θActual,hCont,hData⟩:=lift_actual_family ha hK hSource y hy θRef hθ
    (fun x=>(hNear x).trans_lt (hSmall x))
  refine ⟨θActual,hCont,?_⟩
  intro x
  have hD:=hData x
  refine ⟨hD.1,?_,?_⟩
  · exact hD.2.1.trans (mul_le_mul_of_nonneg_left (hNear x) (by positivity))
  · have hCost:=hD.2.2.trans (mul_le_mul_of_nonneg_left (hNear x) (by norm_num : (0:ℝ)≤144))
    simpa only [hRot x,sub_zero,y,t,τ,Δ,SourceNormalizationExteriorC1.components,ClusterCorrectedTransport.centers,
      TransportMoment.centroid,CorrectedEnergyStatic.center] using! hCost

end EulerLean.Patch.ActualMeasuredScatteringDirection
