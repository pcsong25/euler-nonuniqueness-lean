import EulerLean.Patch.HierarchyAlignedPositions
import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Patch.SourceProbabilityMoments

/-!
# Actual aligned quantities in the nth-source gradient estimate

Source PDF23,47--48, the position relations and coefficients after(5.13).
Original tag transport and INITIAL Top plus honest current finite carriers
give BOTH first integrabilities and true scaled density centroids BEFORE
the literal P,Q expressions are rewritten. The SAME offset cancels from
P exactly. Only actual normalized centered-position differences appear;
no relative-error envelope, phase or graph is assigned.

The coefficient weight is the original tau_n. Observed/donor clocks and
the three same-index companions in the matched-lower sum are unchanged.
This algebra does not claim a new raw field bound or temporal regularity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAlignedSourceQuantitiesC1
open Set MeasureTheory Euler CorrectedEnergyStatic
open HierarchyAlignedPositions
open scoped ENNReal

/-- Literal original physical centroid configurations at the SAME time. -/
def configuration (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (t:ℝ) : Fin 2→ℕ→Fin 4→Plane :=
  fun a j l=>CorrectedEnergyStatic.center (μ a j l t)

private theorem mean_eq (ρ:Fin 4→Plane→ℝ) :
    HierarchyNthSourceGradientClock.mean ρ=
      Vortex.SourceRigidResidual.mean (fun l=>CorrectedEnergyStatic.center (ρ l)) := by
  simp only [HierarchyNthSourceGradientClock.mean,Vortex.SourceRigidResidual.mean,
    Vortex.centroid,Fin.sum_univ_four,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

theorem at_time (q L δ:ℝ) (N:Fin 2→ℕ) (k n:ℕ) (i:Fin 4)
    (_hkN:∀a,k≤N a) (_hnN:∀a,n≤N a)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀a,Flow.IsInvertibleRegularLagrangianFlowOn (H a)
      (fun t=>canonicalVelocity (Ω a t)) (X a) (Y a))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀a j,j≤N a→∀l,Flow.ExactTransportOn (H a) (μ a j l) (μ₀ a j l) (X a))
    (hTop:∀a j,j≤N a→∀l,MemLp (μ₀ a j l) ⊤ volume)
    (t:ℝ) (ht:∀a,t∈Icc (0:ℝ) (H a)) (Z:Fin 2→Plane)
    (hcarrier:∀a j,j≤N a→∀l,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z a+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ a j l t x=0) :
    let b:=configuration μ t
    let ρ:=fun a l=>μ a n l t
    let Δy:=fun j l=>normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l
    let P:=fun w=>HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1)
      (b 0 k i+w) (b 1 k i+w)
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)
    let Pc:=‖alignedCenterDifference L b n k‖+Scales.positionRatio q L k*‖Δy k i‖
    (∀a j,j≤N a→∀l,
      Integrable (fun x:Plane=>μ a j l t x • x) volume ∧
      Integrable (fun y:Plane=>CanonicalSpatialRescaling.density (Scales.d q L j) 1 (μ a j l t) y • y) volume ∧
      CorrectedEnergyStatic.center (CanonicalSpatialRescaling.density (Scales.d q L j) 1 (μ a j l t))=
        (Scales.d q L j)⁻¹ • b a j l) ∧
    Q=∑l,‖Δy n l‖ ∧
    ∀w:Plane,
      P w=‖Scales.R L k • alignedCenterDifference L b n k+Scales.d q L k • Δy k i‖/Scales.R L k ∧
      P w≤Pc ∧
      256*Scales.tau q L n*Scales.h L^Scales.beta q*P w+
        16*Scales.positionRatio q L n^3*Q+1408*Scales.eta q L n^2*V≤
      256*Scales.tau q L n*Scales.h L^Scales.beta q*Pc+
        16*Scales.positionRatio q L n^3*(∑l,‖Δy n l‖)+1408*Scales.eta q L n^2*V := by
  dsimp only
  let b:=configuration μ t
  let ρ:=fun (a:Fin 2) (l:Fin 4)=>μ a n l t
  let Δy:=fun j l=>normalizedPosition q L b 0 j l-normalizedPosition q L b 1 j l
  have hMom (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4):=
    SourceProbabilityMoments.centroid (Scales.d_pos q L j)
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow a) (htr a j hj l)
        (hTop a j hj l) t (ht a)).1 (hcarrier a j hj l)
  have hMean (a:Fin 2):HierarchyNthSourceGradientClock.mean (ρ a)=HierarchyAlignedPositions.center b a n:=
    mean_eq (ρ a)
  have hQ:HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)=∑l,‖Δy n l‖:=by
    simp only [HierarchyNthSourceGradientClock.shapeDifference,hMean]
    change (∑l,‖(b 0 n l-HierarchyAlignedPositions.center b 0 n)-
      (b 1 n l-HierarchyAlignedPositions.center b 1 n)‖)/Scales.d q L n=∑l,‖Δy n l‖
    simp only [Δy,normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  refine ⟨fun a j hj l=>hMom a j hj l,hQ,?_⟩
  intro w
  have hP:HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0 k i+w) (b 1 k i+w)=
      ‖Scales.R L k • alignedCenterDifference L b n k+Scales.d q L k • Δy k i‖/Scales.R L k:=by
    simp only [HierarchyNthSourceGradientClock.positionDifference,hMean]
    rw [sub_sub_sub_comm,add_sub_add_right_eq_sub]
    change ‖(b 0 k i-b 1 k i)-centerDifference b n‖/Scales.R L k=_
    have he:b 0 k i-b 1 k i=centerDifference b n+
        (Scales.R L k • alignedCenterDifference L b n k+Scales.d q L k • Δy k i):=by
      rw [←add_assoc]
      exact position_difference q L b n k i
    rw [he,add_sub_cancel_left]
  have hPb:HierarchyNthSourceGradientClock.positionDifference L k (ρ 0) (ρ 1) (b 0 k i+w) (b 1 k i+w)≤
      ‖alignedCenterDifference L b n k‖+Scales.positionRatio q L k*‖Δy k i‖:=by
    rw [hP]
    calc
      _≤(‖Scales.R L k • alignedCenterDifference L b n k‖+
          ‖Scales.d q L k • Δy k i‖)/Scales.R L k:=
        div_le_div_of_nonneg_right (norm_add_le _ _) (Scales.R_pos L k).le
      _=_:=by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (Scales.R_pos L k).le,
          Real.norm_of_nonneg (Scales.d_pos q L k).le,add_div,
          mul_div_cancel_left₀ _ (Scales.R_pos L k).ne',←div_mul_eq_mul_div]
        rfl
  refine ⟨hP,hPb,?_⟩
  rw [hQ]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hPb
      (mul_nonneg (mul_nonneg (by norm_num) (Scales.tau_pos q L n).le)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)) le_rfl) le_rfl

end EulerLean.Patch.HierarchyAlignedSourceQuantitiesC1
