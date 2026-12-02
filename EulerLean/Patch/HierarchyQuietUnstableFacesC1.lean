import EulerLean.Patch.HierarchySourceStableBoundC1
import EulerLean.Scales.ReferenceBoxSmall

/-!
# Actual outward unstable faces of the quiet reference box

Source PDF pp.33--34,(4.7), and p.69, Proposition6.7. The SAME original
canonical-total/tag transports, initial finite partition and source disks,
and honest WHOLE stopped chart/carriers/variance data produce the actual
unstable derivative residual internally. No U jet, current norm, residual,
quiet nonexit, first-exit or shooting certificate is supplied.

CV is the already proved shared source residual coefficient. BRef=CV+1
is fixed before L, every index, cutoff, phase and history. The literal
width b=tau_n*h^beta+eta_n^2 is genuinely positive. At either actual face
U=sign*BRef*b, the exact source-box saddle coefficient >=3/2 gives a true
strict signed outward margin. Nonzero ACTUAL deriv then gives genuine
HasDerivAt via the primary derivative theorem, including both signs.

Queries are ONLY genuine interior normalized times s in (0,T/tau_n),
with the original physical-zero clock. Initial-time right/within jets,
family exit-map continuity, quiet selection, positive DeltaU crossing,
and the exact main theorem remain separate. Existing one-L reference-box
smallness can put the fixed faces inside the chart; no new scale choice,
phase retuning or geometry beyond the provided stopped history occurs.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietUnstableFacesC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

def referenceConstant (Cvar : ℝ) : ℝ := HierarchySourceStableBoundC1.stableConstant Cvar+1

theorem unstable_faces {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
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
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
    let BRef:=referenceConstant Cvar
    let b:=Scales.ReferenceBox.width q L n
    0<b ∧ ∀ s∈Ioo (0:ℝ) S, ∀ sign:ℝ, (sign=1 ∨ sign=-1) →
      U s=sign*BRef*b →
      HasDerivAt U (deriv U s) s ∧
        ((3/2:ℝ)*BRef-CV)*b≤sign*deriv U s ∧
        0<((3/2:ℝ)*BRef-CV)*b := by
  dsimp only
  let τ:=Scales.tau q L n
  let S:=T/τ
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  let BRef:=referenceConstant Cvar
  let b:=Scales.ReferenceBox.width q L n
  have hShape:0≤HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1.le
  have hOffset:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
    (sq_nonneg _).trans (le_max_right _ _)
  have hCV:0≤CV:=by
    dsimp only [CV,HierarchySourceStableBoundC1.stableConstant]
    exact mul_nonneg hShape (by positivity)
  have hB:0<BRef:=by
    change 0<CV+1
    linarith only [hCV]
  have hb:0<b:=add_pos_of_pos_of_nonneg
    (mul_pos (Scales.tau_pos q L n) (Real.rpow_pos_of_pos (Scales.h_pos L) _)) (sq_nonneg _)
  have hMarginFace:0<((3/2:ℝ)*BRef-CV)*b:=by
    have hh:0<(3/2:ℝ)*BRef-CV:=by
      change 0<(3/2:ℝ)*(CV+1)-CV
      linarith only [hCV]
    exact mul_pos hh hb
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  have hData:=HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  obtain ⟨_hU0,_hV0,_hAAC,_hUAC,_hVAC,_hVI,hRate,_⟩:=hData
  refine ⟨hb,?_⟩
  intro s hs sign hsign hFace
  have hR:|deriv U s-coordinateRate (A s,U s,V s)*U s|≤CV*b:=by
    have hh:=hRate s hs
    change |deriv A s|+|deriv U s-coordinateRate (A s,U s,V s)*U s|+
      |deriv V s+coordinateRate (A s,U s,V s)*V s|≤CV*b at hh
    linarith only [hh,abs_nonneg (deriv A s),
      abs_nonneg (deriv V s+coordinateRate (A s,U s,V s)*V s)]
  have hLower: (3/2:ℝ)≤coordinateRate (A s,U s,V s):=
    SourceSaddleRateLowerBound.three_halves_le (A s) (U s) (V s)
      (hA s (Ioo_subset_Icc_self hs)) (hU s (Ioo_subset_Icc_self hs))
      (hV s (Ioo_subset_Icc_self hs))
  have hLin: (3/2:ℝ)*(BRef*b)≤coordinateRate (A s,U s,V s)*(BRef*b):=
    mul_le_mul_of_nonneg_right hLower (mul_nonneg hB.le hb.le)
  have hOut:((3/2:ℝ)*BRef-CV)*b≤sign*deriv U s:=by
    have hLo:=(abs_le.mp hR).1
    have hHi:=(abs_le.mp hR).2
    rcases hsign with rfl | rfl
    · simp only [one_mul] at hFace ⊢
      rw [hFace] at hLo hLin
      nlinarith only [hLo,hLin]
    · simp only [neg_one_mul] at hFace ⊢
      rw [hFace] at hHi hLin
      nlinarith only [hHi,hLin]
  have hNonzero:deriv U s≠0:=by
    intro hz
    have hh:=hMarginFace.trans_le hOut
    rw [hz,mul_zero] at hh
    exact (lt_irrefl (0:ℝ)) hh
  exact ⟨(differentiableAt_of_deriv_ne_zero hNonzero).hasDerivAt,hOut,hMarginFace⟩

end EulerLean.Patch.HierarchyQuietUnstableFacesC1
