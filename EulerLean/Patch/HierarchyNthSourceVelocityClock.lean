import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Euler.IntervalFlowRestriction

/-!
# The actual nth-source velocity row on the original observing clock

Source printed51, the fine SOURCE j=n at the larger endpoint. Genuine
original transport and actual all-order source comparison precede the
m=0 velocity row. Exact physical clock coefficients retain actual
center/shape displacements and BOTH original physical variance sums.
No graph at n, relative envelope or current variance cap is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNthSourceVelocityClock
open Set Filter MeasureTheory Euler CorrectedEnergyStatic
open HierarchyNthSourceGradientClock Vortex.ConfigurationField
open scoped ENNReal Topology

theorem at_time {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    {k n:ℕ} (hkn:k<n)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn (H κ) (fun s=>canonicalVelocity (Ω κ s)) (X κ) (Y κ))
    (μ:Fin 2→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→Fin 4→Plane→ℝ)
    (htr:∀κ i,Flow.ExactTransportOn (H κ) (μ κ i) (μ₀ κ i) (X κ))
    (h1:∀κ i,MemLp (μ₀ κ i) 1 volume) (hTop:∀κ i,MemLp (μ₀ κ i) ⊤ volume)
    (hpos:∀κ i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ κ i y)
    (hmass:∀κ i,(∫y:Plane,μ₀ κ i y)=1)
    (t:ℝ) (ht:∀κ,t∈Icc (0:ℝ) (H κ)) (Z x:Fin 2→Plane)
    (hcarrier:∀κ i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n)→μ κ i t y=0)
    (hx:∀κ,x κ∈Metric.closedBall (Z κ+(Scales.R L k:Plane)) (2*δ*Scales.R L k)) :
    let ρ₁:=fun i=>μ 0 i t
    let ρ₂:=fun i=>μ 1 i t
    HierarchyNthSourceJetComparison.Comparison q L n k ρ₁ ρ₂ (x 0) (x 1) ∧
    (Scales.tau q L n/Scales.R L k)*‖HierarchyVelocitySplitting.configuration q L strength (fun _ i=>ρ₁ i) n (x 0)-
      HierarchyVelocitySplitting.configuration q L strength (fun _ i=>ρ₂ i) n (x 1)‖≤
      64*Scales.tau q L n*Scales.h L^Scales.beta q*positionDifference L k ρ₁ ρ₂ (x 0) (x 1)+
      4*Scales.positionRatio q L n^3*shapeDifference q L n ρ₁ ρ₂+
      128*Scales.eta q L n^2*varianceFactor q L n ρ₁ ρ₂ :=by
  dsimp only
  have hFlow (h:Fin 2):Flow.IsInvertibleRegularLagrangianFlowOn t
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h):=(hflow h).restrict (ht h).1 (ht h).2
  have hTransport (h:Fin 2) (i:Fin 4):Flow.ExactTransportOn t (μ h i) (μ₀ h i) (X h):=
    (htr h i).restrict (ht h).2
  have hBase:=HierarchyNthSourceJetComparison.at_time (q:=q) hL hδ hδmax hkn hFlow μ μ₀ hTransport h1 hTop hpos hmass
    t ⟨(ht 0).1,le_rfl⟩ Z x hcarrier hx
  let ρ₁:=fun i:Fin 4=>μ 0 i t
  let ρ₂:=fun i:Fin 4=>μ 1 i t
  let R:=Scales.R L k
  let d:=Scales.d q L n
  let a:=Scales.a q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let P:=positionDifference L k ρ₁ ρ₂ (x 0) (x 1)
  let Q:=shapeDifference q L n ρ₁ ρ₂
  let V:=varianceFactor q L n ρ₁ ρ₂
  have hR:0<R:=Scales.R_pos L k
  have hd:0<d:=Scales.d_pos q L n
  have ha:0<a:=Scales.a_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hP:0≤P:=div_nonneg (norm_nonneg _) hR.le
  have hQ:0≤Q:=div_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg _)) hd.le
  have hVar (κ:Fin 2):0≤∑i:Fin 4,variance (μ κ i t) :=
    Finset.sum_nonneg (fun i _=>(hBase.1 κ i).2.2.2)
  have hV:0≤V:=div_nonneg (add_nonneg (hVar 0) (hVar 1)) (sq_nonneg _)
  have hRP : R*P=‖(x 0-mean ρ₁)-(x 1-mean ρ₂)‖ := by
    dsimp only [P,positionDifference,R]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.R_pos L k).ne']
  have hdQ : d*Q=∑i:Fin 4,‖(center (ρ₁ i)-mean ρ₁)-(center (ρ₂ i)-mean ρ₂)‖ := by
    dsimp only [Q,shapeDifference,d]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Scales.d_pos q L n).ne']
  have haV : a^2*V=(∑i:Fin 4,variance (ρ₁ i))+(∑i:Fin 4,variance (ρ₂ i)) := by
    dsimp only [V,varianceFactor,a]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (Scales.a_pos q L n).ne')]
  have hDisp : (∑i:Fin 4,‖(x 0-center (ρ₁ i))-(x 1-center (ρ₂ i))‖)≤4*R*P+d*Q := by
    have hh:=displacement_sum ρ₁ ρ₂ (x 0) (x 1)
    rw [←hRP,←hdQ] at hh
    exact hh.trans_eq (by ring)
  have hRnk : Scales.R L n≤R := StoppedHierarchySeparation.radius_antitone
    (Scales.L_pos_of_log_eight_le hL).le hkn.le
  have hnMem : n∈(Finset.range (n+1)).erase k :=
    Finset.mem_erase.mpr ⟨hkn.ne.symm,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hMassCoeff : Γ/R^2≤4*Scales.h L^Scales.beta q := by
    have hTerm:=Finset.single_le_sum
      (s:=(Finset.range (n+1)).erase k)
      (f:=fun j=>Scales.Gamma q L j/(max (Scales.R L k) (Scales.R L j))^2)
      (fun j _=>div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _)) hnMem
    rw [max_eq_left hRnk] at hTerm
    exact hTerm.trans (HierarchyExteriorFiniteGradient.other_index_mass_sum_le hq hL hScale hkn.le)
  have hTranslation:τ*Γ*d/R^3≤Scales.positionRatio q L n^3:=by
    simpa only [one_mul,one_pow,div_one] using
      (HierarchyRelativeCoefficientSums.nth_translation (q:=q) hL (by norm_num : (0:ℝ)<1) hkn)
  have hVariance:τ*Γ*a^2/R^4≤Scales.eta q L n^2:=by
    simpa only [one_mul,one_pow,div_one] using
      (HierarchyRelativeCoefficientSums.nth_variance hq hL (by norm_num : (0:ℝ)<1) hkn)
  have hPos:16*(τ*Γ/R^2)*P≤64*τ*Scales.h L^Scales.beta q*P:=by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMassCoeff hτ.le) hP
    calc
      _=16*(τ*(Γ/R^2)*P):=by ring
      _≤16*(τ*(4*Scales.h L^Scales.beta q)*P):=mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_:=by ring
  have hShape:4*(τ*Γ*d/R^3)*Q≤4*Scales.positionRatio q L n^3*Q:=by
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTranslation hQ)
      (by norm_num : (0:ℝ)≤4)
    convert! hh using 1 <;> ring
  have hVarianceTerm:128*(τ*Γ*a^2/R^4)*V≤128*Scales.eta q L n^2*V:=by
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVariance hV)
      (by norm_num : (0:ℝ)≤128)
    convert! hh using 1 <;> ring
  refine ⟨hBase.2,?_⟩
  rcases hBase.2 with ⟨_,_,_,_,_,_,_,hVelocity,_,_⟩
  rw [abs_of_pos hΓ] at hVelocity
  apply (mul_le_mul_of_nonneg_left hVelocity (div_pos hτ hR).le).trans
  calc
    _≤(τ/R)*(Γ*((1/(R/2)^2)*(4*R*P+d*Q)+(16/(R/2)^3)*(a^2*V))):=by
      rw [haV]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hDisp (by positivity)) le_rfl) hΓ.le) (div_pos hτ hR).le
    _=16*(τ*Γ/R^2)*P+4*(τ*Γ*d/R^3)*Q+128*(τ*Γ*a^2/R^4)*V:=by
      field_simp [hR.ne']
      ring
    _≤64*τ*Scales.h L^Scales.beta q*P+4*Scales.positionRatio q L n^3*Q+
        128*Scales.eta q L n^2*V:=add_le_add (add_le_add hPos hShape) hVarianceTerm

end EulerLean.Patch.HierarchyNthSourceVelocityClock
