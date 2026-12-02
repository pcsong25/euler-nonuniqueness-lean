import EulerLean.Patch.BootstrapArcMaterialScaling
import EulerLean.Patch.BootstrapInitialSections
import EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1
import EulerLean.Patch.HierarchySourceInitialImpulse

/-! The dipole in (5.5) is the physical signed first moment of four
probabilities. Its initial value comes from the original disk centers
for both histories, including the originally rotated finest donor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDonorImpulse
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open HierarchyQuietSelectedNeutralUpperC1
open scoped ENNReal
variable {q L H:ℝ} {N n:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

/-- Every physical signed first moment vanishes at the original physical time zero,
for both histories and all finite levels, as in Proposition 5.1. -/
def InitiallyZero (h:Pair q L N hq) : Prop :=
  ∀b:Fin 2,∀j≤N,impulse q L (canonicalTags h b) j 0=0

theorem physical (hg:Regime C B r h H) (mode:Fin 2) (hn:n≤N) {t:ℝ} (ht:t∈Icc (0:ℝ) H) :
    let μ:=canonicalTags h mode n
    let Γ:=Gamma q L n
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) (fun i=>μ i t)
    Integrable (fun x:Plane=>ω x • x) volume ∧
      impulse q L (canonicalTags h mode) n t=Γ • signedImpulse (centers h mode n t) := by
  have hp (i:Fin 4):=BootstrapArcMaterial.probability_at hg mode ht n i
  have hc (i:Fin 4):=SourceProbabilityMoments.centroid (d_pos q L n) ((hp i).1 ⊤)
    (BootstrapChartMaterial.macro_carrier hg mode ht hn i)
  have hs:=HierarchySourceInitialImpulse.raw_impulse (Gamma q L n) (fun i=>canonicalTags h mode n i t)
    (fun i=>(hc i).1)
  have he:(fun i=>center (canonicalTags h mode n i t))=centers h mode n t:=
    funext fun i=>integral_congr_ae ((hp i).2.2.2.mono fun x hx=>congrArg (fun w:ℝ=>w • x) hx)
  exact ⟨hs.1,hs.2.trans (congrArg (fun b=>Gamma q L n • signedImpulse b) he)⟩

theorem zero (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState} (hprep:Prepared h P v ψ)
    (mode:Fin 2) (hn:n≤N) : impulse q L (canonicalTags h mode) n 0=0 := by
  have hz:=(physical hg mode hn (t:=0) ⟨le_rfl,hg.2.2.choose_spec.2.1.1.1⟩).2
  rw [hz,BootstrapInitialSections.centers_zero]
  obtain ⟨p,hp⟩:=hprep
  let j:Fin (N+1):=⟨n,Nat.lt_succ_of_le hn⟩
  have hInit:signedImpulse (h.initialCenters mode n)=0:=by
    fin_cases mode
    · change signedImpulse (h.initialCenters 0 n)=0
      rw [show h.initialCenters 0 n=(fun i=>QuietHierarchyEulerParameterFamily.centers q L P p (j,i))
        from funext fun i=>(hp j i).1]
      simp [QuietHierarchyEulerParameterFamily.centers,signedImpulse_eq,CenteredGeometry.configuration,
        CenteredGeometry.points]
      module
    · change signedImpulse (h.initialCenters 1 n)=0
      rw [show h.initialCenters 1 n=(fun i=>TriggeredHierarchyInitialData.centers q L P p v ψ (j,i))
        from funext fun i=>(hp j i).2]
      exact TriggeredHierarchyInitialData.impulse_zero p v ψ j
  rw [hInit,smul_zero]

/-- For the original transported disks the physical integral at zero is exactly
circulation times the signed sum of the prescribed disk centers. -/
theorem initiallyZero_iff_centers (hg:Regime C B r h H) :
    InitiallyZero h ↔ ∀b:Fin 2,∀j≤N,signedImpulse (h.initialCenters b j)=0 := by
  have htime:(0:ℝ)∈Icc 0 H:=⟨le_rfl,hg.2.2.choose_spec.2.1.1.1⟩
  have eq (b:Fin 2) (j:ℕ) (hj:j≤N) : impulse q L (canonicalTags h b) j 0=
      Gamma q L j • signedImpulse (h.initialCenters b j):=by
    rw [(physical hg b hj htime).2,BootstrapInitialSections.centers_zero]
  constructor
  · intro hz b j hj
    exact (smul_eq_zero.mp ((eq b j hj).symm.trans (hz b j hj))).resolve_left (Gamma_pos q L j).ne'
  · intro hz b j hj
    rw [eq b j hj,hz b j hj,smul_zero]

theorem initiallyZero_of_prepared (hg:Regime C B r h H) {P ψ:ℝ} {v:VortexState}
    (hp:Prepared h P v ψ) : InitiallyZero h := fun b _ hj=>zero hg hp b hj

theorem dynamics (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (hn:n≤N) :
    let μ:=canonicalTags h mode
    let I:=impulse q L μ n
    let ω:=ClusterVarianceDynamics.clusterVorticity (fun i=>Gamma q L n*strength i) (μ n)
    let F:=fun t=>HierarchyExteriorFiniteGradient.field q L N n strength (fun j i=>μ j i t)
    AbsolutelyContinuousOnInterval I 0 1 ∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt I (TransportMoment.centroidRate ω F t) t) ∧
      ∀t∈Icc (0:ℝ) 1,I t=I 0+∫s in 0..t,TransportMoment.centroidRate ω F s := by
  obtain ⟨hf,hw,htag⟩:=on_unit h h3 mode
  obtain ⟨_,hAC,_,_,_,_,hJet,hFTC⟩:=HierarchySignedImpulseDynamicsC1.at_index zero_lt_one hn hf hw
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (canonicalTags h mode) (initial h mode) (fun k _ i=>(htag k i).1) (EventuallyEq.of_eq (initial_partition h mode))
    (fun k _ i=>(disk_properties h mode k i).1 1) (fun k _ i=>(disk_properties h mode k i).1 ⊤)
    (fun i=>(disk_properties h mode n i).2.2.2) (fun i=>(htag n i).2.1)
  exact ⟨hAC,hJet,hFTC⟩

end EulerLean.Patch.BootstrapDonorImpulse
