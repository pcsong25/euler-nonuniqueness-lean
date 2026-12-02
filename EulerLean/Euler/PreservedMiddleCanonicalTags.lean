import EulerLean.Euler.PreservedMiddleCanonicalHistory

/-!
# Unsigned tags on the SAME already chosen three-branch history

All three total factory families are supplied before the arbitrary initial
tag. This theorem chooses no flow/factory. The suffix tag starts from an
explicit compact representative of its actual middle endpoint. Reflection
does NOT negate the unsigned tag. Two original concatenations transport it
on the SAME maps as PreservedMiddleCanonicalHistory. The original middle
tag is retained pointwise, including both closed unit endpoints.

An explicit compact representative of the true auxiliary anchor is only
an AE change of initial transport datum, never a pointwise replacement of
the history. Physical age remains bigtime-1. No signed finite-partition,
outside Euler momentum, endpoint jet or temporal infinity is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PreservedMiddleCanonicalTags
open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

def density (N M P : ℝ → Plane → ℝ) : ℝ → Plane → ℝ :=
  Flow.ConcatenatedIntervalFlow.density 1 (ReflectedCanonicalTransport.density 1 N)
    (Flow.ConcatenatedIntervalFlow.density 1 M P)

theorem middle_eq {N M P : ℝ → Plane → ℝ} (hTrace : N 0 = M 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : density N M P (1+t) = M t := by
  by_cases hz : t = 0
  · subst t
    funext x
    simpa only [density,Flow.ConcatenatedIntervalFlow.density,add_zero,le_refl,
      if_true,ReflectedCanonicalTransport.density,sub_self] using congrFun hTrace x
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have houter : ¬1+t ≤ 1 := by linarith only [htpos]
    have he : 1+t-1=t := by ring
    funext x
    simp only [density,Flow.ConcatenatedIntervalFlow.density,if_neg houter,he,if_pos ht.2]

/-- Actual initial tag data, not supplied transport certificates, lift to
the SAME fixed total-factory maps. The total suffix may in particular be
the already chosen compact endpoint factory from `exists_history`. -/
theorem properties {Ω₀ Ωplus₀ : Plane → ℝ}
    (hΩ₁ : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (hPlus₁ : MemLp Ωplus₀ 1 volume) (hPlusTop : MemLp Ωplus₀ ⊤ volume)
    {R RN RP : ℝ}
    (hsΩ : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → Ω₀ x = 0)
    (hsN : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RN → -Ω₀ x = 0)
    (hsP : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RP → Ωplus₀ x = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    {XN : ℕ → ℝ → C(Labels RN, Plane)} {XP : ℕ → ℝ → C(Labels RP, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion Ω₀ hΩ₁ n R (X n))
    (hXN : ∀ n, RegularizedEuler.Conclusion (fun x => -Ω₀ x) hΩ₁.neg n RN (XN n))
    (hXP : ∀ n, RegularizedEuler.Conclusion Ωplus₀ hPlus₁ n RP (XP n))
    {μ₀ : Plane → ℝ} (hμ₁ : MemLp μ₀ 1 volume) (hμTop : MemLp μ₀ ⊤ volume)
    (hcμ : HasCompactSupport μ₀) :
    let M := transported μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
    let N := transported μ₀ (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
    let F := PreservedMiddleCanonicalHistory.forward
      (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
      (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
      (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.forward Ωplus₀ RP XP)
    ∃ Rt > 0,
      let μplus₀ := Patch.SourceInitialRearrangement.compactRepresentative
        (Metric.closedBall (0 : Plane) Rt) (M 1)
      μplus₀ =ᵐ[volume] M 1 ∧ MemLp μplus₀ 1 volume ∧ MemLp μplus₀ ⊤ volume ∧
      HasCompactSupport μplus₀ ∧
      let P := transported μplus₀ (BoundedEulerFlow.inverse Ωplus₀ RP XP)
      Flow.ExactTransportOn 3 (density N M P) (N 1) F ∧
      AEStronglyMeasurable (Function.uncurry (density N M P))
        (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) ∧
      density N M P 0 = N 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, density N M P (1+t) = M t) ∧
      MemLp (N 1) 1 volume ∧ MemLp (N 1) ⊤ volume ∧
      ∃ Ra > 0, (∀ᵐ x ∂(volume : Measure Plane),
          x ∉ Metric.closedBall (0 : Plane) Ra → N 1 x = 0) ∧
        let μanchor := Patch.SourceInitialRearrangement.compactRepresentative
          (Metric.closedBall (0 : Plane) Ra) (N 1)
        μanchor =ᵐ[volume] N 1 ∧ MemLp μanchor 1 volume ∧ MemLp μanchor ⊤ volume ∧
        HasCompactSupport μanchor ∧ Flow.ExactTransportOn 3 (density N M P) μanchor F := by
  obtain ⟨hM,_,_,_,hMtr,hMzero,hMASM,_,Rt,hRt,_,hMRep⟩ :=
    ConstructedCanonicalTagData.properties hΩ₁ hΩTop hsΩ hX hμ₁ hμTop hcμ
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have he := hMRep 1 ht1
  let μplus₀ := Patch.SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (0 : Plane) Rt) (transported μ₀ (BoundedEulerFlow.inverse Ω₀ R X) 1)
  have hμPlus₁ : MemLp μplus₀ 1 volume := he.2.1
  have hμPlusTop : MemLp μplus₀ ⊤ volume := he.2.2.1
  have hμPlusCS : HasCompactSupport μplus₀ := he.2.2.2
  obtain ⟨hN,hNtotaltr,_,_,hNtr,hNzero,hNASM,hNCur,Ra,hRa,hsNtag,hNRep⟩ :=
    ConstructedCanonicalTagData.properties hΩ₁.neg hΩTop.neg hsN hXN hμ₁ hμTop hcμ
  obtain ⟨_,_,_,_,hPtr,_,hPASM,_⟩ :=
    ConstructedCanonicalTagData.properties hPlus₁ hPlusTop hsP hXP hμPlus₁ hμPlusTop hμPlusCS
  let N := transported μ₀ (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
  let M := transported μ₀ (BoundedEulerFlow.inverse Ω₀ R X)
  let P := transported μplus₀ (BoundedEulerFlow.inverse Ωplus₀ RP XP)
  have hRef := ReflectedCanonicalTransport.canonical_properties (by norm_num : (0 : ℝ) ≤ 1)
    hN hNtotaltr hΩ₁.neg hΩTop.neg
  have hRefTr := ReflectedCanonicalTransport.exactTransport (by norm_num : (0 : ℝ) ≤ 1) hN hNtr
  have hRefASM := ReflectedCanonicalTransport.aestronglyMeasurable hNASM
  have hEnd : ReflectedCanonicalTransport.density 1 N 1=μ₀ := by
    change N (1-1)=μ₀
    simpa only [sub_self] using! hNzero
  have hJoin : μ₀ =ᵐ[volume] ReflectedCanonicalTransport.density 1 N 1 :=
    Eventually.of_forall (fun x => (congrFun hEnd x).symm)
  have hQtr := Flow.ConcatenatedIntervalFlow.exactTransport (by norm_num : (0 : ℝ) ≤ 1)
    hM hMtr hPtr he.1
  have hQASM := CanonicalConcatenatedTransport.aestronglyMeasurable_density hMASM hPASM
  have hBigTr := Flow.ConcatenatedIntervalFlow.exactTransport (by norm_num : (0 : ℝ) ≤ 1)
    hRef.2.1 hRefTr hQtr hJoin
  have hBigASM := CanonicalConcatenatedTransport.aestronglyMeasurable_density hRefASM hQASM
  have hA := hNRep 1 ht1
  have hTrace : N 0=M 0 := hNzero.trans hMzero.symm
  have hTr : Flow.ExactTransportOn 3 (density N M P) (N 1)
      (PreservedMiddleCanonicalHistory.forward
        (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
        (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
        (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.forward Ωplus₀ RP XP)) := by
    simpa only [density,PreservedMiddleCanonicalHistory.forward,
      show (1 : ℝ)+(1+1)=3 by norm_num] using! hBigTr
  refine ⟨Rt,hRt,he.1,hμPlus₁,hμPlusTop,hμPlusCS,hTr,?_,?_,?_,
    (hNCur 1 ht1).1,(hNCur 1 ht1).2.2.1,Ra,hRa,hsNtag 1 ht1,
    hA.1,hA.2.1,hA.2.2.1,hA.2.2.2,?_⟩
  · simpa only [density,μplus₀,show (1 : ℝ)+(1+1)=3 by norm_num] using! hBigASM
  · funext x
    simp only [density,Flow.ConcatenatedIntervalFlow.density,zero_le_one,if_true,
      ReflectedCanonicalTransport.density,sub_zero]
  · exact fun t ht => middle_eq hTrace t ht
  · exact (Patch.SourceInitialRearrangement.exactTransportOn_congr_initial hA.1).mpr hTr

end EulerLean.Euler.PreservedMiddleCanonicalTags
