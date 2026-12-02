import EulerLean.Patch.FourProbabilitySourceJetDifference
import EulerLean.Patch.HierarchyRelativeCoefficientSums
import EulerLean.Patch.HierarchyVelocitySplitting
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual nth-source comparison at one original physical time

Source PDF pp.47--48, the nth whole-source row of (5.12). TWO original
canonical regular Lagrangian flows transport the selected four unsigned
tags from genuine initial L1/Top, nonnegative, unit-mass data. At the SAME
original physical query time, current properties are derived from those
actual inverse flows before any moment or canonical identity is used.

Honest current coarse carriers yield actual centroid localization and
TRUE centered carriers of radius2*delta*R_n. No tiny core is substituted.
Original Gaussian scale ordering and the fixed delta margin prove
4*radius<=R_k/2 and the actual endpoint separations for k<n. The full signed
four-tag comparison then gives original K/DK/D2K rows, actual first/second
jets, whole-neighborhood gradient identities and all three physical
comparisons with exact displacement and variance sums.

Comparison is a transparent OUTPUT-only proposition about the literal
HierarchyVelocitySplitting.configuration, not a supplied field/jet law.
No total-field split is claimed without an initial total partition. No
variance cap, relative envelope, source clock reset, phase or crossing is
assumed. Original-clock coefficient estimates remain the next application.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceJetComparison
open Set Filter MeasureTheory Euler CorrectedEnergyStatic KernelGradient KernelSecondOperator
open Vortex.ConfigurationField
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

def Comparison (q L:ℝ) (n k:ℕ) (μ ν:Fin 4→Plane→ℝ) (x₁ x₂:Plane) : Prop :=
  let Γ:=Scales.Gamma q L n
  let ell:=Scales.R L k/2
  let f:=HierarchyVelocitySplitting.configuration q L strength (fun _ i=>μ i) n
  let g:=HierarchyVelocitySplitting.configuration q L strength (fun _ i=>ν i) n
  (∀i:Fin 4,
      Integrable (fun y:Plane=>μ i y • y) volume ∧ Integrable (fun y:Plane=>ν i y • y) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-center (μ i)‖^2) volume ∧
      Integrable (fun y:Plane=>ν i y*‖y-center (ν i)‖^2) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • kernel (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • kernel (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • gradient (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • gradient (x₂-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*μ i y) • secondOperator (x₁-y)) volume ∧
      Integrable (fun y:Plane=>(Γ*strength i*ν i y) • secondOperator (x₂-y)) volume) ∧
    HasFDerivAt (f) (∑i:Fin 4,∫y:Plane,(Γ*strength i*μ i y) • gradient (x₁-y)) x₁ ∧
    HasFDerivAt (g) (∑i:Fin 4,∫y:Plane,(Γ*strength i*ν i y) • gradient (x₂-y)) x₂ ∧
    HasFDerivAt (fderiv ℝ (f))
      (∑i:Fin 4,∫y:Plane,(Γ*strength i*μ i y) • secondOperator (x₁-y)) x₁ ∧
    HasFDerivAt (fderiv ℝ (g))
      (∑i:Fin 4,∫y:Plane,(Γ*strength i*ν i y) • secondOperator (x₂-y)) x₂ ∧
    (fderiv ℝ (f)=ᶠ[𝓝 x₁]
      (fun z=>∑i:Fin 4,fderiv ℝ (canonicalVelocity (fun y=>Γ*strength i*μ i y)) z)) ∧
    (fderiv ℝ (g)=ᶠ[𝓝 x₂]
      (fun z=>∑i:Fin 4,fderiv ℝ (canonicalVelocity (fun y=>Γ*strength i*ν i y)) z)) ∧
    ‖f x₁-g x₂‖≤|Γ| *((1/ell^2)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (16/ell^3)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) ∧
    ‖fderiv ℝ (f) x₁-fderiv ℝ (g) x₂‖≤
      |Γ| *((2/ell^3)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (88/ell^4)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i)))) ∧
    ‖fderiv ℝ (fderiv ℝ (f)) x₁-fderiv ℝ (fderiv ℝ (g)) x₂‖≤
      |Γ| *((6/ell^4)*(∑i:Fin 4,‖(x₁-center (μ i))-(x₂-center (ν i))‖)+
      (176/ell^5)*((∑i:Fin 4,variance (μ i))+(∑i:Fin 4,variance (ν i))))

theorem at_time {T q L δ:ℝ} (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    {k n:ℕ} (hkn:k<n)
    {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (fun s=>canonicalVelocity (Ω κ s)) (X κ) (Y κ))
    (μ:Fin 2→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→Fin 4→Plane→ℝ)
    (htr:∀κ i,Flow.ExactTransportOn T (μ κ i) (μ₀ κ i) (X κ))
    (h1:∀κ i,MemLp (μ₀ κ i) 1 volume) (hTop:∀κ i,MemLp (μ₀ κ i) ⊤ volume)
    (hpos:∀κ i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ κ i y)
    (hmass:∀κ i,(∫y:Plane,μ₀ κ i y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z x:Fin 2→Plane)
    (hcarrier:∀κ i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ κ i t y=0)
    (hx:∀κ,x κ∈Metric.closedBall (Z κ+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) :
    (∀κ i,Integrable (fun y:Plane=>μ κ i t y • y) volume ∧
      center (μ κ i t)∈Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n) ∧
      (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ κ i t)) (2*δ*Scales.R L n)→μ κ i t y=0) ∧
      0≤variance (μ κ i t)) ∧
    Comparison q L n k (fun i=>μ 0 i t) (fun i=>μ 1 i t) (x 0) (x 1) := by
  have hcur1 (κ:Fin 2) (i:Fin 4):MemLp (μ κ i t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow κ) (htr κ i) (h1 κ i) t ht).1
  have hcurTop (κ:Fin 2) (i:Fin 4):MemLp (μ κ i t) ⊤ volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow κ) (htr κ i) (hTop κ i) t ht).1
  have hProb (κ:Fin 2) (i:Fin 4):=ActiveTransportTransfer.properties_of_original_transport
    ((hflow κ).inverse_at t ht) (htr κ i t ht) (memLp_one_iff_integrable.mp (h1 κ i)) (hpos κ i)
  have hMass (κ:Fin 2) (i:Fin 4):(∫y:Plane,μ κ i t y)=1 := (hProb κ i).2.2.trans (hmass κ i)
  have hCenter (κ:Fin 2) (i:Fin 4):=SourceProbabilityCentroidBall.centroid_mem_closedBall
    (hcur1 κ i) (hcurTop κ i) (hProb κ i).2.1 (hMass κ i)
    (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier κ i)
  have hCentered (κ:Fin 2) (i:Fin 4):
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ κ i t)) (2*δ*Scales.R L n)→μ κ i t y=0 := by
    filter_upwards [hcarrier κ i] with y hy hout
    by_cases hyB:y∈Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n)
    · apply False.elim
      apply hout
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      have hyN : ‖y-(Z κ+(Scales.R L n:Plane))‖≤δ*Scales.R L n := by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hyB
      have hbN : ‖(Z κ+(Scales.R L n:Plane))-center (μ κ i t)‖≤δ*Scales.R L n := by
        simpa only [CorrectedEnergyStatic.center,norm_sub_rev] using (hCenter κ i).2.1
      calc
        _≤‖y-(Z κ+(Scales.R L n:Plane))‖+‖(Z κ+(Scales.R L n:Plane))-center (μ κ i t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤δ*Scales.R L n+δ*Scales.R L n := add_le_add hyN hbN
        _=_ := by ring
    · exact hy hyB
  have hRnk : Scales.R L n≤Scales.R L k :=
    (StoppedHierarchySeparation.finer_radius_le_eighth hL hkn).trans
      (div_le_self (Scales.R_pos L k).le (by norm_num))
  have hFar : 4*(2*δ*Scales.R L n)≤Scales.R L k/2 := by
    calc
      _=(8*δ)*Scales.R L n := by ring
      _≤(8*(1/64))*Scales.R L n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδmax (by norm_num)) (Scales.R_pos L n).le
      _=Scales.R L n/8 := by ring
      _≤Scales.R L k/8 := div_le_div_of_nonneg_right hRnk (by norm_num)
      _≤Scales.R L k/2 := div_le_div_of_nonneg_left (Scales.R_pos L k).le (by norm_num) (by norm_num)
  have hSep (κ:Fin 2) (i:Fin 4):Scales.R L k/2≤‖x κ-center (μ κ i t)‖ := by
    have hh:=StoppedHierarchySeparation.ball_gap hL hδ.le hδmax hkn.ne (Z κ) (x κ)
      (center (μ κ i t)) (hx κ) (hCenter κ i).2.2
    rw [max_eq_left hRnk] at hh
    exact hh
  have hFull:=FourProbabilitySourceJetDifference.bounds (fun i=>μ 0 i t) (fun i=>μ 1 i t)
    (hcurTop 0) (hcurTop 1) (fun i=>(hProb 0 i).2.1) (fun i=>(hProb 1 i).2.1)
    (hMass 0) (hMass 1) (mul_pos (mul_pos (by norm_num) hδ) (Scales.R_pos L n))
    (half_pos (Scales.R_pos L k)) hFar (hCentered 0) (hCentered 1)
    (Scales.Gamma q L n) (x 0) (x 1) (hSep 0) (hSep 1)
  have hID (κ:Fin 2):FourProbabilitySourceJetDifference.field (Scales.Gamma q L n) (fun i=>μ κ i t)=
      HierarchyVelocitySplitting.configuration q L strength (fun _ i=>μ κ i t) n := by
    funext z
    exact ClusterImpulse.canonical_vorticity (fun i=>Scales.Gamma q L n*strength i)
      (fun i=>μ κ i t) (hcur1 κ) (hcurTop κ) z
  rw [hID 0,hID 1] at hFull
  refine ⟨?_,hFull⟩
  intro κ i
  refine ⟨(hCenter κ i).1,(hCenter κ i).2.2,hCentered κ i,?_⟩
  exact integral_nonneg_of_ae ((hProb κ i).2.1.mono fun y hy=>mul_nonneg hy (sq_nonneg _))

end EulerLean.Patch.HierarchyNthSourceJetComparison
