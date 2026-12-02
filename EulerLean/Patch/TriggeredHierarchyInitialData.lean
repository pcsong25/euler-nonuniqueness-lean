import EulerLean.Patch.QuietHierarchyEulerParameterFamily
import EulerLean.Vortex.Proposition24
import EulerLean.Vortex.SourceSectionRadiusScaling

/-!
# A single initial rotation at the top finite-hierarchy index

Source PDF69, the perturbed-data paragraph of Proposition6.7. Fix ONE
quiet initial parameter. Only the four disks at index N are replaced;
every lower center and unsigned disk function remains LITERALLY the same.
Radii a_n and signed strengths Gamma_n*(+,+,-,-) are unchanged.

The top configuration is the literal R_N+d_N*rotation(exp psi)*central(u0).
The FULL first witness of Proposition2.4 is chosen ONCE, BEFORE all source
scales, cutoffs, quiet parameters and rotation angles. Its actual outgoing
orbit, normalized limiting direction, weighted coefficient, forcing tail
and moment conclusions are retained together for that SAME orbit.
The outgoing direction is not identified with an inverse-chart angle.

Actual translated-disk first-row integrability precedes evaluation and
signed-impulse cancellation. Real-angle center continuity and ONE common
finite initial carrier are derived; the latter uses the true Pi norm of
the fixed outgoing central configuration and rotation isometry. No size2
small-chart bound is imposed on the large outgoing section. Actual top
normalized half axes give A=1,V=0,U>0,C>0 and physical radius d_N^2*8K^2.

This is an initial-data producer. It does not construct Euler factories,
choose a time-dependent phase, prove a triggered history or crossing,
identify the effective receiver angle, or establish Proposition6.7 in full.
The supplied quiet parameter may be the separately selected quiet datum;
no quiet selection or new large-L choice is performed here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyInitialData
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open SignedMoment GeneralPairs KernelGradient RemoteGradient ReceiverCoefficient
open scoped Topology ENNReal

def centers (q L B : ℝ) {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (j : QuietHierarchyEulerParameterFamily.Indices N) : Plane :=
  if (j.1 : ℕ)=N then (Scales.R L N : Plane)+Scales.d q L N •
    rotation (Circle.exp ψ) (centralState v.1 v.2 j.2) else QuietHierarchyEulerParameterFamily.centers q L B p j

def initial (q L B : ℝ) {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) : Plane→ℝ :=
  TranslatedDiskLp.finiteDensity Finset.univ (QuietHierarchyEulerParameterFamily.radii q L) (QuietHierarchyEulerParameterFamily.strengths q L)
    (centers q L B p v ψ)

def initialTag (q L B : ℝ) {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (j : QuietHierarchyEulerParameterFamily.Indices N) : Plane→ℝ :=
  TranslatedDiskLp.density (QuietHierarchyEulerParameterFamily.radii q L j) (centers q L B p v ψ j)

theorem continuous_centers {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState) :
    Continuous (centers q L B p v) := by
  apply continuous_pi
  intro j
  by_cases hj : (j.1 : ℕ)=N
  · simp only [centers,if_pos hj,rotation_apply]
    fun_prop
  · simp only [centers,if_neg hj]
    exact continuous_const

theorem lower_initial_eq {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (n : Fin (N+1)) (hn : (n : ℕ)<N) (i : Fin 4) :
    centers q L B p v ψ (n,i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i) ∧
    initialTag q L B p v ψ (n,i)=
      TranslatedDiskLp.density (QuietHierarchyEulerParameterFamily.radii q L (n,i)) (QuietHierarchyEulerParameterFamily.centers q L B p (n,i)) := by
  have he : (n : ℕ)≠N := Nat.ne_of_lt hn
  constructor <;> simp [centers,initialTag,he]

theorem impulse_zero {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (n : Fin (N+1)) :
    signedImpulse (fun i => centers q L B p v ψ (n,i))=0 := by
  by_cases hn : (n : ℕ)=N
  · simp only [signedImpulse_eq,centers,if_pos hn,centralState_zero,centralState_one,
      centralState_two,centralState_three,map_neg,smul_neg]
    module
  · let z := (Reconstruction.fromSaddle 1 (p.val n) 0 0).1
    let w := (Reconstruction.fromSaddle 1 (p.val n) 0 0).2
    simp only [signedImpulse_eq,centers,if_neg hn]
    change ((Scales.R L n : Plane)+Scales.d q L n • (0/2+z))+
      ((Scales.R L n : Plane)+Scales.d q L n • (0/2-z))-
      ((Scales.R L n : Plane)+Scales.d q L n • (-0/2+w))-
      ((Scales.R L n : Plane)+Scales.d q L n • (-0/2-w))=0
    simp only [neg_zero,zero_div,zero_add,zero_sub]
    module

theorem disk_moments {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (j : QuietHierarchyEulerParameterFamily.Indices N) :
    Integrable (fun x : Plane => initialTag q L B p v ψ j x • x) volume ∧
      (∫ x : Plane, initialTag q L B p v ψ j x • x)=centers q L B p v ψ j := by
  have hI := InitialClusterEnergy.integrable_weighted_translated
    (QuietHierarchyEulerParameterFamily.radii q L j) (centers q L B p v ψ j) continuous_id
  have hc := InitialClusterEnergy.center_translatedDensity
    (Scales.a_pos q L j.1) (centers q L B p v ψ j)
  simpa only [initialTag,QuietHierarchyEulerParameterFamily.radii,CorrectedEnergyStatic.center,TranslatedDiskLp.density,
    InitialClusterEnergy.translatedDensity,sub_eq_add_neg,id_eq] using And.intro hI hc

theorem disk_impulse_zero {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) (n : Fin (N+1)) :
    (∑ i : Fin 4, (Scales.Gamma q L n*strength i) •
      ∫ x : Plane, initialTag q L B p v ψ (n,i) x • x)=0 := by
  simp_rw [(disk_moments p v ψ _).2, mul_smul]
  rw [←Finset.smul_sum]
  change Scales.Gamma q L n • signedImpulse (fun i => centers q L B p v ψ (n,i))=0
  rw [impulse_zero,smul_zero]

theorem top_axes {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) :
    (CenteredChart.axesCLM (fun i => (Scales.d q L N)⁻¹ •
      centers q L B p v ψ (Fin.last N,i))).1=
        (rotation (Circle.exp ψ) v.1,rotation (Circle.exp ψ) v.2) := by
  have hc (i : Fin 4) : (Scales.d q L N)⁻¹ • centers q L B p v ψ (Fin.last N,i)=
      (Scales.d q L N)⁻¹ • (Scales.R L N : Plane)+
        rotation (Circle.exp ψ) (centralState v.1 v.2 i) := by
    simp [centers,smul_add,(Scales.d_pos q L N).ne']
  apply Prod.ext
  · change ((Scales.d q L N)⁻¹ • centers q L B p v ψ (Fin.last N,0)-
      (Scales.d q L N)⁻¹ • centers q L B p v ψ (Fin.last N,1))/2=rotation (Circle.exp ψ) v.1
    rw [hc,hc,add_sub_add_left_eq_sub,centralState_zero,centralState_one,map_neg]
    change (rotation (Circle.exp ψ) v.1- -rotation (Circle.exp ψ) v.1)/2=_
    ring
  · change ((Scales.d q L N)⁻¹ • centers q L B p v ψ (Fin.last N,2)-
      (Scales.d q L N)⁻¹ • centers q L B p v ψ (Fin.last N,3))/2=rotation (Circle.exp ψ) v.2
    rw [hc,hc,add_sub_add_left_eq_sub,centralState_two,centralState_three,map_neg]
    change (rotation (Circle.exp ψ) v.2- -rotation (Circle.exp ψ) v.2)/2=_
    ring

theorem top_radius {q L B : ℝ} {N : ℕ} (p : QuietHierarchyEulerParameterFamily.Parameters q L B N)
    (v : VortexState) (ψ : ℝ) :
    SourceSectionRadius.radius (fun i => centers q L B p v ψ (Fin.last N,i))=
      (Scales.d q L N)^2*Intrinsic.R v.1 v.2 := by
  have he : (fun i => centers q L B p v ψ (Fin.last N,i))=
      (fun i => (Scales.R L N : Plane)+Scales.d q L N •
        RotationNormalization.rotateConfiguration (Circle.exp ψ) (centralState v.1 v.2) i) := by
    funext i
    simp [centers,RotationNormalization.rotateConfiguration]
  rw [he,SourceSectionRadiusScaling.radius_affine,SourceSectionRadius.radius_rotation,
    SourceSectionRadius.radius_central]

theorem common_initial_carrier {q L B : ℝ} {N : ℕ}
    (p : QuietHierarchyEulerParameterFamily.Parameters q L B N) (v : VortexState) :
    ∃ R>0, ∀ ψ x, x∉Metric.closedBall (0 : Plane) R → initial q L B p v ψ x=0 := by
  classical
  let b (j : QuietHierarchyEulerParameterFamily.Indices N) : ℝ :=
    ‖QuietHierarchyEulerParameterFamily.centers q L B p j‖+‖(Scales.R L N : Plane)‖+
      |Scales.d q L N| * ‖centralState v.1 v.2‖+|QuietHierarchyEulerParameterFamily.radii q L j|
  have hb (j : QuietHierarchyEulerParameterFamily.Indices N) : 0≤b j := by
    dsimp only [b]
    positivity
  let R : ℝ := (∑ j : QuietHierarchyEulerParameterFamily.Indices N, b j)+1
  have hR : 0<R := by
    dsimp only [R]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun j _ => hb j)) zero_lt_one
  have hState (i : Fin 4) : ‖centralState v.1 v.2 i‖≤‖centralState v.1 v.2‖ :=
    norm_le_pi_norm _ i
  have hCenter (ψ : ℝ) (j : QuietHierarchyEulerParameterFamily.Indices N) :
      ‖centers q L B p v ψ j‖+QuietHierarchyEulerParameterFamily.radii q L j≤b j := by
    have ha := le_abs_self (QuietHierarchyEulerParameterFamily.radii q L j)
    by_cases hj : (j.1 : ℕ)=N
    · have hh := norm_add_le (Scales.R L N : Plane)
        (Scales.d q L N • rotation (Circle.exp ψ) (centralState v.1 v.2 j.2))
      rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map] at hh
      have hm := mul_le_mul_of_nonneg_left (hState j.2) (abs_nonneg (Scales.d q L N))
      simp only [centers,if_pos hj]
      dsimp only [b]
      linarith only [hh,hm,ha,norm_nonneg (QuietHierarchyEulerParameterFamily.centers q L B p j)]
    · simp only [centers,if_neg hj]
      dsimp only [b]
      have ht : 0≤|Scales.d q L N| * ‖centralState v.1 v.2‖ := by positivity
      linarith only [ha,ht,norm_nonneg (Scales.R L N : Plane)]
  refine ⟨R,hR,fun ψ x hx => ?_⟩
  apply Finset.sum_eq_zero
  intro j _
  have hout : x∉Metric.ball (centers q L B p v ψ j) (QuietHierarchyEulerParameterFamily.radii q L j) := by
    intro hin
    have hi : ‖x-centers q L B p v ψ j‖<QuietHierarchyEulerParameterFamily.radii q L j := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hin
    have hh := norm_add_le (x-centers q L B p v ψ j) (centers q L B p v ψ j)
    rw [sub_add_cancel] at hh
    have hj := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp only [R]
    linarith only [hh,hi,hCenter ψ j,hj]
  have hz := InitialClusterEnergy.translatedDensity_zero_of_notMem hout
  simpa only [initial,TranslatedDiskLp.finiteDensity,TranslatedDiskLp.density,
    InitialClusterEnergy.translatedDensity,sub_eq_add_neg,mul_zero] using
      congrArg (fun a : ℝ => QuietHierarchyEulerParameterFamily.strengths q L j*a) hz

/-- Select the FULL Proposition2.4 witness ONCE, before all hierarchy data.
The same orbit retains every original forcing, tail and moment conclusion. -/
theorem exists_source_family (K : ℝ) (hK : 16≤K) :
    ∃ a<0, ∃ u : ℝ→VortexState,
      (∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      Intrinsic.A (u 0).1 (u 0).2=1 ∧ ActualSaddle.V (u 0).1 (u 0).2=0 ∧
      0<ActualSaddle.U (u 0).1 (u 0).2 ∧ 0<Intrinsic.C (u 0).1 (u 0).2 ∧
      Intrinsic.R (u 0).1 (u 0).2=8*K^2 ∧ OutgoingAsymptotics.outDirection u=1 ∧
    ∃ C₀ > 0, (∀ σ γ : ℝ, 0 < σ → 0 < γ → ∀ ψ : ℝ,
      let r := σ ^ 2 / γ
      0 < r ∧
      (∑ i : Fin 4, γ * strength i) = 0 ∧
      IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi 0) ∧
      |(∫ s in Ioi 0, Real.exp (-lambda * s) * actualForcing u r ψ s) -
        SignedCoefficient.H ψ| ≤ C₀ * r ∧
      (∀ S ≥ 0, IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi S) ∧
        |∫ s in Ioi S, Real.exp (-lambda * s) * actualForcing u r ψ s| ≤
          C₀ * (1 + S + r) * Real.exp (-lambda * S)) ∧
      ∀ s ≥ 0,
        let y := sourcePositions u σ γ ψ s
        signedImpulse y = 0 ∧
        γ • secondMoment y = γ ^ 2 • actualMoment u r ψ s ∧
        ‖actualMoment u r ψ s - (2 * s) • modeTensor (rotation (Circle.exp ψ) 1)‖ ≤ C₀ * r ∧
        |actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s| ≤ C₀ * r ∧
        |actualForcing u r ψ s| ≤ C₀ * (s + r) ∧
        ∀ D > 0, (∀ i : Fin 4, ‖y i‖ ≤ D / 2) →
          γ • sourceGradient (D : Plane) y =
            thirdContraction (D : Plane) (γ • secondMoment y) + sourceRemainder (D : Plane) γ y ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 + ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) ∧
          thirdContraction (D : Plane) (γ • secondMoment y) =
            (γ ^ 2 / D ^ 4) • B (actualMoment u r ψ s)) ∧
      ∀ (q L B : ℝ) (N : ℕ) (p : QuietHierarchyEulerParameterFamily.Parameters q L B N),
        Continuous (centers q L B p (u 0)) ∧
        (∃ R>0, ∀ ψ x, x∉Metric.closedBall (0 : Plane) R → initial q L B p (u 0) ψ x=0) ∧
        ∀ ψ : ℝ,
          (∀ (n : Fin (N+1)), (n : ℕ)<N → ∀ i : Fin 4,
            centers q L B p (u 0) ψ (n,i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i) ∧
            initialTag q L B p (u 0) ψ (n,i)=TranslatedDiskLp.density
              (QuietHierarchyEulerParameterFamily.radii q L (n,i))
              (QuietHierarchyEulerParameterFamily.centers q L B p (n,i))) ∧
          (∀ j : QuietHierarchyEulerParameterFamily.Indices N,
            Integrable (fun x : Plane => initialTag q L B p (u 0) ψ j x • x) volume ∧
            (∫ x : Plane, initialTag q L B p (u 0) ψ j x • x)=centers q L B p (u 0) ψ j) ∧
          (∀ n : Fin (N+1), signedImpulse (fun i => centers q L B p (u 0) ψ (n,i))=0 ∧
            (∑ i : Fin 4, (Scales.Gamma q L n*strength i) •
              ∫ x : Plane, initialTag q L B p (u 0) ψ (n,i) x • x)=0) ∧
          let zw := (CenteredChart.axesCLM (fun i => (Scales.d q L N)⁻¹ •
            centers q L B p (u 0) ψ (Fin.last N,i))).1
          Intrinsic.A zw.1 zw.2=1 ∧ ActualSaddle.V zw.1 zw.2=0 ∧
          0<ActualSaddle.U zw.1 zw.2 ∧ 0<Intrinsic.C zw.1 zw.2 ∧
          SourceSectionRadius.radius (fun i => centers q L B p (u 0) ψ (Fin.last N,i))=
            (Scales.d q L N)^2*(8*K^2) := by
  obtain ⟨a,ha,u,hu,hA,hV,hU,hC,hR,hDir,C₀,hC₀,hFull⟩ := (proposition_2_4 K hK).1
  refine ⟨a,ha,u,hu,hA,hV,hU,hC,hR,hDir,C₀,hC₀,hFull,?_⟩
  intro q L B N p
  refine ⟨continuous_centers p (u 0),common_initial_carrier p (u 0),fun ψ => ?_⟩
  refine ⟨fun n hn i => lower_initial_eq p (u 0) ψ n hn i,
    fun j => disk_moments p (u 0) ψ j,
    fun n => ⟨impulse_zero p (u 0) ψ n,disk_impulse_zero p (u 0) ψ n⟩,?_⟩
  rw [top_axes]
  simp only [RotationNormalization.A_rotation,RotationNormalization.V_rotation,
    RotationNormalization.U_rotation,RotationNormalization.C_rotation]
  exact ⟨hA,hV,hU,hC,by rw [top_radius,hR]⟩

end EulerLean.Patch.TriggeredHierarchyInitialData
