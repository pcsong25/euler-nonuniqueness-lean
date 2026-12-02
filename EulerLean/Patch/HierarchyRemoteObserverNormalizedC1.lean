import EulerLean.Patch.HierarchyRemoteObserverAverageC1
import EulerLean.Patch.HierarchyFineObserverCoefficients

/-!
# Actual normalized remote patch observer with its literal variance factor

Source printed51: apply the actual chart-free observer estimate BEFORE
normalizing the original physical time and receiving radius. The sharp
Hessian is bounded at the same-index coarse radius, then the proved fine
patch coefficient retains eta_n squared and p_n to the fourth power.
The actual variance divided by original a_n squared remains explicit;
no concentration allowance, chart, phase or desired error is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyRemoteObserverNormalizedC1
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex
open scoped ENNReal Topology

theorem at_time {q L δ T:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hδ:0<δ) (hδmax:δ≤1/64) {n N:ℕ} (hnN:n+1≤N)
    (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {Ω:ℝ→Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω s)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀m≤N,∀i,Flow.ExactTransportOn T (μ m i) (μ₀ m i) X)
    (h1:∀m≤N,∀i,MemLp (μ₀ m i) 1 volume)
    (hTop:∀m≤N,∀i,MemLp (μ₀ m i) ⊤ volume)
    (hpos:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ m i x)
    (hmass:∀m≤N,∀i,(∫x:Plane,μ₀ m i x)=1)
    {k:ℕ} (hkn:k≤n+1) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀m≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ m i t x=0):
    let F:=HierarchyExteriorFiniteGradient.field q L N (n+1) ε (fun m i=>μ m i t)
    let b:=fun i=>center (μ (n+1) i t)
    let A:=∑i:Fin 4,variance (μ (n+1) i t)
    let V:=A/(Scales.a q L (n+1))^2
    (∀i,Integrable (fun x:Plane=>μ (n+1) i t x • x) volume ∧
      Integrable (fun x:Plane=>μ (n+1) i t x • F x) volume ∧
      Integrable (fun x:Plane=>μ (n+1) i t x*‖x-b i‖^2) volume) ∧ 0≤V ∧
    (Scales.tau q L (n+1)/Scales.R L k)*
      ‖SourceRigidResidual.mean (fun i=>∫x:Plane,μ (n+1) i t x • F x)-
        SourceRigidResidual.mean (fun i=>F (b i))‖≤
      64*(Scales.eta q L (n+1))^2*Scales.positionRatio q L (n+1)^4*V :=by
  dsimp only
  classical
  let F:=HierarchyExteriorFiniteGradient.field q L N (n+1) ε (fun m i=>μ m i t)
  let b:=fun i=>center (μ (n+1) i t)
  let A:=∑i:Fin 4,variance (μ (n+1) i t)
  let V:=A/(Scales.a q L (n+1))^2
  have hActual:=HierarchyRemoteObserverAverageC1.at_time hq hL hδ hδmax hnN ε hε
    hflow μ μ₀ htr h1 hTop hpos hmass t ht Z hcarrier
  have hVar (i:Fin 4):0≤variance (μ (n+1) i t):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr (n+1) hnN i t ht) (memLp_one_iff_integrable.mp (h1 (n+1) hnN i)) (hpos (n+1) hnN i)
    exact integral_nonneg_of_ae (hp.2.1.mono (fun x hx=>mul_nonneg hx (sq_nonneg _)))
  have hA:0≤A:=Finset.sum_nonneg (fun i _=>hVar i)
  have hV:0≤V:=div_nonneg hA (sq_nonneg _)
  have hPower:Scales.R L n^(Scales.nu q-3)≤Scales.R L (n+1)^(Scales.nu q-3):=
    Real.rpow_le_rpow_of_nonpos (Scales.R_pos L (n+1))
      (StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le (Nat.le_succ n))
      (by linarith only [Scales.nu_le_fifty_nine_div_twenty_eight hq])
  have hH:256*Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)≤
      256*Scales.h L^Scales.beta q*Scales.R L (n+1)^(Scales.nu q-3):=
    mul_le_mul_of_nonneg_left hPower (mul_nonneg (by norm_num)
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
  have hPhysical:‖SourceRigidResidual.mean (fun i=>∫x:Plane,μ (n+1) i t x • F x)-
      SourceRigidResidual.mean (fun i=>F (b i))‖≤
      (256*Scales.h L^Scales.beta q*Scales.R L (n+1)^(Scales.nu q-3))*A/4:=
    hActual.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH hA) (by norm_num))
  have hWeight:= (HierarchyFineObserverCoefficients.weights hq hL hkn).2
  refine ⟨hActual.1,hV,?_⟩
  calc
    _≤(Scales.tau q L (n+1)/Scales.R L k)*
        ((256*Scales.h L^Scales.beta q*Scales.R L (n+1)^(Scales.nu q-3))*A/4):=
      mul_le_mul_of_nonneg_left hPhysical (div_pos (Scales.tau_pos q L (n+1)) (Scales.R_pos L k)).le
    _=64*(Scales.tau q L (n+1)*(Scales.a q L (n+1))^2/Scales.R L k*
        (Scales.h L^Scales.beta q*Scales.R L (n+1)^(Scales.nu q-3)))*V:=by
      dsimp only [V]
      field_simp [(Scales.a_pos q L (n+1)).ne',(Scales.R_pos L k).ne']
      ring
    _≤64*((Scales.eta q L (n+1))^2*Scales.positionRatio q L (n+1)^4)*V:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight (by norm_num)) hV
    _=64*(Scales.eta q L (n+1))^2*Scales.positionRatio q L (n+1)^4*V:=by ring

end EulerLean.Patch.HierarchyRemoteObserverNormalizedC1
