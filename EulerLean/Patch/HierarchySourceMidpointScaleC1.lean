import EulerLean.Patch.HierarchySourceMidpointConfinementC1
import EulerLean.Patch.HierarchySourceInitialMidpoint
import EulerLean.Scales.ExteriorClockCosts
import EulerLean.Scales.UniformMargins

/-!
# All three physical/normalized midpoint scale bounds

Source PDF p.33,(4.6). The actual original-flow midpoint Gronwall estimate
and ORIGINAL transported source disks derive the initial zero value and the
confinement; no initial midpoint or rate oracle is supplied. Honest stopped
mean-radius2d_n and TOTAL PHYSICAL variance4*Cvar*a_n² are the provisional
compact-stage geometry/concentration inputs, on the SAME whole interval.
The source scale eta_n<=1 implies a_n<=d_n before the forcing bound.

Physical durationT<=1 and h^beta<=1 bound the true integrating factor by
exp64. ONE literal constant depending only on Cvar is fixed BEFORE q,L,n,N,
phase and history. Taking the max of a base constant and its square retains
that SAME constant in ALL THREE source bounds, with powers1+7alpha,5alpha,
9alpha and physical clock tau unchanged. Exact exponential scale algebra
precedes division by positive d_n/tau_n. Initial mean/shape/phase untouched.

The provisional radius/variance bounds, their simultaneous improvement and
stopped-history construction remain separate. No complete Proposition4.3,
integrated action/rotation/W allowance or main theorem is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceMidpointScaleC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField HierarchySourceMidpointDynamicsC1 Scales
open scoped ENNReal Topology

private def baseConstant (Cvar : ℝ) : ℝ := 256*(8+2*Cvar)*Real.exp 64

/-- One constant before every scale, cutoff, phase and physical history. -/
def offsetConstant (Cvar : ℝ) : ℝ := max (baseConstant Cvar) ((baseConstant Cvar)^2)

private theorem physical_hessian_clock_eq {q : ℝ} (hq : 3 ≤ q) (L : ℝ) (n : ℕ) :
    (Scales.d q L n)^2*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))=
      Scales.h L^(Scales.beta q+2)*Scales.R L n^(1+7*Scales.alpha q) := by
  rw [d_eq_exp,nu_eq_two_add_three_alpha hq,rho_eq_one_add_two_alpha hq]
  simp only [h]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

private theorem squared_offset_clock_eq (q L : ℝ) (n : ℕ) :
    (Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))^2/Scales.tau q L n=
      Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q) := by
  rw [tau_eq_exp]
  simp only [h,div_eq_mul_inv,←Real.exp_neg]
  rw [mul_pow]
  simp_rw [ExteriorHierarchySums.radius_power_eq_exp,←Real.exp_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  unfold beta
  ring


/-- The three exact source midpoint exponents for the actual original flow. -/
theorem bound {T q L δ Cvar : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hCvar : 0 ≤ Cvar) {n N : ℕ} (hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ j, HasCompactSupport (μ₀ n j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (A0 U0 V0 θ : ℝ)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • Vortex.CenteredGeometry.configuration A0 U0 V0 θ 0 i)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖midpoint (μ n) t‖ ≤ offsetConstant Cvar*Scales.h L^(Scales.beta q+2)*Scales.R L n^(1+7*Scales.alpha q) ∧
      ‖midpoint (μ n) t‖/Scales.d q L n ≤
        offsetConstant Cvar*Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q) ∧
      (‖midpoint (μ n) t‖/Scales.d q L n)^2/Scales.tau q L n ≤
        offsetConstant Cvar*Scales.h L^(3*Scales.beta q)*Scales.R L n^(9*Scales.alpha q) := by
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let B := Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3)
  let M1 := 64*Scales.h L^Scales.beta q
  let M2 := 256*B
  let F := 2*M2*(2*d)^2+(M2/2)*(4*Cvar*(Scales.a q L n)^2)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (Scales.h_pos L) _) (Real.rpow_pos_of_pos (Scales.R_pos L n) _)
  have hL0 : 0 ≤ L := (Scales.L_pos_of_log_eight_le hL).le
  have hη : Scales.eta q L n ≤ 1 := by
    exact mul_le_one₀ (Scales.etaStar_le_one hq hL0)
      (Real.rpow_pos_of_pos (Scales.d_pos q L n) _).le
      (Real.rpow_le_one hd.le (Scales.d_le_one hq hL0 n) (Scales.E_pos hq).le)
  have ha : Scales.a q L n ≤ d := by
    exact (mul_le_mul_of_nonneg_left hη hd.le).trans_eq (mul_one d)
  have hF : F ≤ (8+2*Cvar)*M2*d^2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Scales.a_pos q L n).le ha 2)
      (show 0 ≤ (M2/2)*(4*Cvar) by dsimp only [M2];positivity)
    dsimp only [F]
    nlinarith only [hh]
  have hZero := (HierarchySourceInitialMidpoint.source_zero hT.le q L n hflow
    (fun i => htr n hnN i) C A0 U0 V0 θ hDisk).2
  have hg := HierarchySourceMidpointConfinementC1.bound hT hq hL hScale hδ hδmax
    (show 0 ≤ 4*Cvar*(Scales.a q L n)^2 by positivity) hnN
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ Z hcarrier hCenters hRadius hVariance
  have hhb : Scales.h L^Scales.beta q ≤ 1 := by
    rw [Scales.h,←Real.exp_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0) (Scales.beta_pos hq).le
  intro t ht
  have ht1 : t ≤ 1 := ht.2.trans hT1
  have hE : Real.exp (M1*t) ≤ Real.exp 64 := Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_left hhb (by norm_num : (0:ℝ)≤64)
    have hM : 0 ≤ M1 := mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    have hh' := mul_le_mul_of_nonneg_left ht1 hM
    dsimp only [M1] at hh'
    nlinarith only [hh,hh'])
  have hPhys : ‖midpoint (μ n) t‖ ≤ baseConstant Cvar*(d^2*B) := by
    have hh := hg t ht
    rw [hZero,norm_zero,zero_add] at hh
    change ‖midpoint (μ n) t‖ ≤ (F*t)*Real.exp (M1*t) at hh
    have hFT : F*t ≤ (8+2*Cvar)*M2*d^2 := by
      calc
        _ ≤ ((8+2*Cvar)*M2*d^2)*t := mul_le_mul_of_nonneg_right hF ht.1
        _ ≤ _ := (mul_le_mul_of_nonneg_left ht1 (by dsimp only [M2];positivity)).trans_eq (mul_one _)
    calc
      _ ≤ (F*t)*Real.exp (M1*t) := hh
      _ ≤ ((8+2*Cvar)*M2*d^2)*Real.exp 64 :=
        mul_le_mul hFT hE (Real.exp_pos _).le (by dsimp only [M2];positivity)
      _ = _ := by dsimp only [baseConstant,M2];ring
  have hNorm : ‖midpoint (μ n) t‖/d ≤ baseConstant Cvar*(d*B) := by
    exact (div_le_iff₀ hd).mpr (hPhys.trans_eq (by ring))
  have hSq : (‖midpoint (μ n) t‖/d)^2/τ ≤ (baseConstant Cvar)^2*((d*B)^2/τ) := by
    have hp := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hd.le) hNorm 2
    exact (div_le_div_of_nonneg_right hp hτ.le).trans_eq (by ring)
  have hPB : d^2*B=Scales.h L^(Scales.beta q+2)*Scales.R L n^(1+7*Scales.alpha q) :=
    physical_hessian_clock_eq hq L n
  have hNB : d*B=Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q) :=
    Scales.ExteriorClockCosts.hessian_clock_eq hq L n
  have hC (x : ℝ) (hx : 0 ≤ x) : baseConstant Cvar*x ≤ offsetConstant Cvar*x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have hC2 (x : ℝ) (hx : 0 ≤ x) : (baseConstant Cvar)^2*x ≤ offsetConstant Cvar*x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hx
  have hPos (b c : ℝ) : 0 ≤ Scales.h L^b*Scales.R L n^c :=
    mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) b).le (Real.rpow_pos_of_pos (Scales.R_pos L n) c).le
  refine ⟨?_,?_,?_⟩
  · rw [hPB] at hPhys
    exact (hPhys.trans (hC _ (hPos _ _))).trans_eq (by ring)
  · rw [hNB] at hNorm
    exact (hNorm.trans (hC _ (hPos _ _))).trans_eq (by ring)
  · rw [hNB,squared_offset_clock_eq] at hSq
    exact (hSq.trans (hC2 _ (hPos _ _))).trans_eq (by ring)

end EulerLean.Patch.HierarchySourceMidpointScaleC1
