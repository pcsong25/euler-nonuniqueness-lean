import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.PhysicalHierarchySourceSpatialBounds
import EulerLean.Patch.HierarchyExteriorAllDerivatives

/-!
# Sharp actual remote caps on the original source clock

Source PDF23,30--32,41--42. The SAME original total/tag transports and
initial partition/probabilities derive the WHOLE-four-cluster-removed
remote field, current source classes and genuine kernel rows FIRST.
Actual spatial smoothness at EVERY point of the closed doubled macroball
extends the sharp all-index Hessian estimate to its boundary by continuity.
This does not assert an endpoint TIME derivative or joint time infinity.

The sharp physical Hessian retains R_n^(nu-3). Its original d_n factor
is bounded by the existing exact hierarchy clock identities, giving the
combined normalized cap320*tau_n*h^beta. A contained physical stage of
duration<=1 gives Md*S<=320*h^beta, uniformly in the cutoff/index.
No actual exterior-reference localization, pair exterior, material cap,
variance bound, temporal norm integrability or stopped regime is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyRemoteClockCapsC1
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

def gradientCap (q L:ℝ) : ℝ := 64*Scales.h L^Scales.beta q
def hessianCap (q L:ℝ) (n:ℕ) : ℝ :=
  256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
def clockCap (q L:ℝ) (n:ℕ) : ℝ :=
  320*Scales.tau q L n*Scales.h L^Scales.beta q

theorem at_time {q L δ T:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z x:Plane)
    (hcarrier:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)) :
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Scales.Gamma q L n*ε j)
      (μ n) (fun s=>canonicalVelocity (Ω s)) t
    Integrable (fun y:Plane=>Ω t y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>ClusterVarianceDynamics.clusterVorticity
        (fun j=>Scales.Gamma q L n*ε j) (μ n) t y • kernel (x-y)) volume ∧
      V=HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t) ∧
      (∀k∈(Finset.range (N+1)).erase n,∀j,
        Integrable (fun y:Plane=>μ k j t y • kernel (x-y)) volume ∧
        Integrable (fun y:Plane=>μ k j t y • gradient (x-y)) volume ∧
        Integrable (fun y:Plane=>μ k j t y • antiLinear (2*Complex.I/(star (x-y))^3)) volume) ∧
      ContDiffAt ℝ 2 V x ∧
      HasFDerivAt V (fderiv ℝ V x) x ∧
      HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) x) x ∧
      ‖fderiv ℝ V x‖≤gradientCap q L ∧
      ‖fderiv ℝ (fderiv ℝ V) x‖≤hessianCap q L n ∧
      Scales.tau q L n*‖fderiv ℝ V x‖+
        Scales.tau q L n*Scales.d q L n*‖fderiv ℝ (fderiv ℝ V) x‖≤clockCap q L n := by
  dsimp only
  let F:=HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  have hp (k:ℕ) (hk:k≤N) (j:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk j t ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hCurrent (k:ℕ) (hk:k≤N) (j:Fin 4):Integrable (μ k j t) volume:=(hp k hk j).1
  have hPos (k:ℕ) (hk:k≤N) (j:Fin 4):∀ᵐy∂(volume:Measure Plane),0≤μ k j t y:=(hp k hk j).2.1
  have hMass (k:ℕ) (hk:k≤N) (j:Fin 4):(∫y:Plane,μ k j t y)=1:=
    (hp k hk j).2.2.trans (hmass k hk j)
  have hID (z:Plane):=HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN ε
    hflow hΩtr μ μ₀ htr hInit h1 hTop t ht z
  have he:ClusterVarianceDynamics.exteriorField (fun j=>Scales.Gamma q L n*ε j)
      (μ n) (fun s=>canonicalVelocity (Ω s)) t=F:=funext (fun z=>(hID z).2.2)
  have hFirst:=HierarchyExteriorFiniteGradient.gradient_bound hq hL hScale hδ.le hδmax hnN ε hε
    (fun k j=>μ k j t) Z x hCurrent hPos hMass hcarrier hx
  have hRows (k:ℕ) (hk:k∈(Finset.range (N+1)).erase n) (j:Fin 4):
      Integrable (fun y:Plane=>μ k j t y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>μ k j t y • gradient (x-y)) volume ∧
      Integrable (fun y:Plane=>μ k j t y • antiLinear (2*Complex.I/(star (x-y))^3)) volume:=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hh:=HierarchyExteriorHessian.source_hessian_bound hL hδ.le hδmax
      (Finset.mem_erase.mp hk).1.symm Z x (hCurrent k hkN j) (hPos k hkN j) (hMass k hkN j)
      hx (hcarrier k hkN j)
    exact ⟨(hFirst.1 k hk j).1,(hFirst.1 k hk j).2,hh.1⟩
  have hSmooth:ContDiffAt ℝ (⊤:ℕ∞) F x:=
    (HierarchyExteriorAllDerivatives.all_orders hq hL hScale hδ.le hδmax hnN ε hε
      (fun k j=>μ k j t) Z x hCurrent hPos hMass hcarrier hx 1 le_rfl).2.1
  have hC2:ContDiffAt ℝ 2 F x:=hSmooth.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hGC1:ContDiffAt ℝ 1 (fderiv ℝ F) x:=hC2.fderiv_right (by norm_num)
  have hHC:ContinuousAt (fderiv ℝ (fderiv ℝ F)) x:=hGC1.continuousAt_fderiv (by norm_num)
  have hClosure:x∈closure (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)):=by
    rw [closure_ball _ (mul_pos (mul_pos (by norm_num:0<(2:ℝ)) hδ) (Scales.R_pos L n)).ne']
    exact hx
  have hH:‖fderiv ℝ (fderiv ℝ F) x‖≤hessianCap q L n:=by
    apply ContinuousWithinAt.closure_le hClosure hHC.norm.continuousWithinAt continuousWithinAt_const
    intro z hz
    exact PhysicalHierarchySourceSpatialBounds.hessian_bound_all_indices hq hL hδ.le hδmax hnN ε hε
      (fun k j=>μ k j t) Z z hCurrent hPos hMass hcarrier hz
  have hHclock:= (Scales.ExteriorClockCosts.clock_bounds hq (Scales.L_pos_of_log_eight_le hL).le n).2.1
  have hτ:0≤Scales.tau q L n:=(Scales.tau_pos q L n).le
  have hd:0≤Scales.d q L n:=(Scales.d_pos q L n).le
  have hAclock:Scales.tau q L n*‖fderiv ℝ F x‖≤64*(Scales.tau q L n*Scales.h L^Scales.beta q):=
    (mul_le_mul_of_nonneg_left hFirst.2.2 hτ).trans_eq (by ring)
  have hHHclock:Scales.tau q L n*Scales.d q L n*‖fderiv ℝ (fderiv ℝ F) x‖≤
      256*(Scales.tau q L n*Scales.h L^Scales.beta q):=by
    calc
      _≤Scales.tau q L n*Scales.d q L n*hessianCap q L n:=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hτ hd)
      _=256*Scales.tau q L n*(Scales.d q L n*
          (Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by unfold hessianCap;ring
      _≤256*Scales.tau q L n*Scales.h L^Scales.beta q:=
        mul_le_mul_of_nonneg_left hHclock (by positivity)
      _=_:=by ring
  rw [he]
  refine ⟨(hID x).1,(hID x).2.1,rfl,hRows,hC2,
    hFirst.2.1.differentiableAt.hasFDerivAt,hGC1.differentiableAt (by norm_num) |>.hasFDerivAt,
    hFirst.2.2,hH,?_⟩
  exact (add_le_add hAclock hHHclock).trans_eq (by unfold clockCap;ring)

theorem stage_duration {q L tin S T:ℝ} {n:ℕ} (htin:0≤tin) (_hS:0≤S)
    (hEnd:tin+Scales.tau q L n*S≤T) (hT:T≤1) :
    0<clockCap q L n ∧ clockCap q L n*S≤320*Scales.h L^Scales.beta q ∧
      (320*Scales.h L^Scales.beta q≤1→clockCap q L n*S≤1) := by
  have hLen:Scales.tau q L n*S≤1:=
    (le_add_of_nonneg_left htin).trans (hEnd.trans hT)
  have hPower:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hPos:0<clockCap q L n:=by
    exact mul_pos (mul_pos (by norm_num) (Scales.tau_pos q L n)) hPower
  have hBound:clockCap q L n*S≤320*Scales.h L^Scales.beta q:=by
    calc
      _=(320*Scales.h L^Scales.beta q)*(Scales.tau q L n*S):=by unfold clockCap;ring
      _≤(320*Scales.h L^Scales.beta q)*1:=
        mul_le_mul_of_nonneg_left hLen (mul_nonneg (by norm_num) hPower.le)
      _=_:=mul_one _
  exact ⟨hPos,hBound,fun hSmall=>hBound.trans hSmall⟩

end EulerLean.Patch.HierarchyRemoteClockCapsC1
