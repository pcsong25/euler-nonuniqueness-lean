import EulerLean.Euler.ConstructedCanonicalTagData
import EulerLean.Euler.ReflectedCanonicalTransport
import EulerLean.Euler.CanonicalConcatenatedTransport

/-!
# A genuine canonical transport history preserving the supplied middle

Only the negative and suffix factories are chosen. The supplied middle
regularized family is untouched, so any already constructed middle Euler
pressure and momentum proof retain their original data. The prefix is
the signed reflection of the factory from -Omega0; the suffix starts from
an explicit compact representative of the actual middle endpoint. Literal
concatenation constructs a canonical RLF on [0,3], with the original middle
density at EVERY shifted unit time, including both endpoints.

There is no weak-Euler claim outside the middle, tag choice, endpoint
off-pole persistence, global endpoint derivative or temporal infinity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.PreservedMiddleCanonicalHistory
open Set Filter MeasureTheory CompactLabelTransport
open scoped ENNReal Topology

def vorticity (N M P : ℝ → Plane → ℝ) : ℝ → Plane → ℝ :=
  Flow.ConcatenatedIntervalFlow.density 1 (ReflectedCanonicalTransport.vorticity 1 N)
    (Flow.ConcatenatedIntervalFlow.density 1 M P)

def forward (XN YN XM XP : ℝ → Plane → Plane) : ℝ → Plane → Plane :=
  Flow.ConcatenatedIntervalFlow.forward 1 (BackwardRegularFlow.backward XN YN 1)
    (Flow.ConcatenatedIntervalFlow.forward 1 XM XP)

def inverse (XN YN YM YP : ℝ → Plane → Plane) : ℝ → Plane → Plane :=
  Flow.ConcatenatedIntervalFlow.inverse 1 (BackwardRegularFlow.inverse XN YN 1)
    (Flow.ConcatenatedIntervalFlow.inverse 1 YM YP)

/-- The exact initial traces handle the joining time; all positive middle
times use the literal time-only branches. No representative congruence is used. -/
theorem middle_eq {N M P : ℝ → Plane → ℝ}
    (hTrace : (fun x => -N 0 x) = M 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    vorticity N M P (1+t) = M t := by
  by_cases hz : t = 0
  · subst t
    funext x
    simpa only [vorticity,Flow.ConcatenatedIntervalFlow.density,add_zero,le_refl,
      if_true,ReflectedCanonicalTransport.vorticity,sub_self] using congrFun hTrace x
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have houter : ¬1+t ≤ 1 := by linarith only [htpos]
    have he : 1+t-1=t := by ring
    funext x
    simp only [vorticity,Flow.ConcatenatedIntervalFlow.density,if_neg houter,he,if_pos ht.2]

/-- Negative and suffix total factories are chosen BEFORE any unsigned tag
query. The actual supplied middle and its physical clock remain unchanged. -/
theorem exists_history {Ω₀ : Plane → ℝ} (hΩ₁ : MemLp Ω₀ 1 volume)
    (hΩTop : MemLp Ω₀ ⊤ volume) {R : ℝ}
    (hsΩ : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → Ω₀ x = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion Ω₀ hΩ₁ n R (X n)) :
    let M := BoundedEulerTransport.vorticity Ω₀ R X
    ∃ Rt > 0,
      let Ωplus₀ := Patch.SourceInitialRearrangement.compactRepresentative
        (Metric.closedBall (0 : Plane) Rt) (M 1)
      Ωplus₀ =ᵐ[volume] M 1 ∧ ∃ hPlus₁ : MemLp Ωplus₀ 1 volume,
      MemLp Ωplus₀ ⊤ volume ∧ HasCompactSupport Ωplus₀ ∧
      ∃ RN > 0, (∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RN → -Ω₀ x = 0) ∧
        ∃ XN : ℕ → ℝ → C(Labels RN, Plane),
          (∀ n, RegularizedEuler.Conclusion (fun x => -Ω₀ x) hΩ₁.neg n RN (XN n)) ∧
          ∃ RP > 0, (∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) RP → Ωplus₀ x = 0) ∧
            ∃ XP : ℕ → ℝ → C(Labels RP, Plane),
              (∀ n, RegularizedEuler.Conclusion Ωplus₀ hPlus₁ n RP (XP n)) ∧
              let N := BoundedEulerTransport.vorticity (fun x => -Ω₀ x) RN XN
              let P := BoundedEulerTransport.vorticity Ωplus₀ RP XP
              let F := forward (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
                (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
                (BoundedEulerFlow.forward Ω₀ R X) (BoundedEulerFlow.forward Ωplus₀ RP XP)
              let G := inverse (BoundedEulerFlow.forward (fun x => -Ω₀ x) RN XN)
                (BoundedEulerFlow.inverse (fun x => -Ω₀ x) RN XN)
                (BoundedEulerFlow.inverse Ω₀ R X) (BoundedEulerFlow.inverse Ωplus₀ RP XP)
              Flow.IsInvertibleRegularLagrangianFlowOn 3
                (fun t => canonicalVelocity (vorticity N M P t)) F G ∧
              Flow.ExactTransportOn 3 (vorticity N M P) (fun x => -N 1 x) F ∧
              AEStronglyMeasurable (Function.uncurry (vorticity N M P))
                (((volume : Measure ℝ).restrict (Icc 0 3)).prod (volume : Measure Plane)) ∧
              MemLp (fun x => -N 1 x) 1 volume ∧ MemLp (fun x => -N 1 x) ⊤ volume ∧
              ∀ t ∈ Icc (0 : ℝ) 1, vorticity N M P (1+t) = M t := by
  have hcΩ : HasCompactSupport Ω₀ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
    intro x hx
    by_contra hn
    exact hx (hsΩ x hn)
  obtain ⟨hM,hMtr,hMzero,hMASM,_,_,_,_,Rt,hRt,_,hRep⟩ :=
    ConstructedCanonicalTagData.properties hΩ₁ hΩTop hsΩ hX hΩ₁ hΩTop hcΩ
  have he := hRep 1 (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  let Ωplus₀ := Patch.SourceInitialRearrangement.compactRepresentative
    (Metric.closedBall (0 : Plane) Rt) (BoundedEulerTransport.vorticity Ω₀ R X 1)
  have hPlus₁ : MemLp Ωplus₀ 1 volume := he.2.1
  have hPlusTop : MemLp Ωplus₀ ⊤ volume := he.2.2.1
  have hPlusCS : HasCompactSupport Ωplus₀ := he.2.2.2
  have hcNeg : HasCompactSupport (fun x => -Ω₀ x) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
    intro x hx
    by_contra hn
    exact hx (show -Ω₀ x=0 by rw [hsΩ x hn,neg_zero])
  obtain ⟨RN,hRN,hsN,XN,hXN,_⟩ :=
    BoundedEulerFlow.exists_limit_regularFlow hΩ₁.neg hΩTop.neg hcNeg
  obtain ⟨RP,hRP,hsP,XP,hXP,_⟩ :=
    BoundedEulerFlow.exists_limit_regularFlow hPlus₁ hPlusTop hPlusCS
  let N := BoundedEulerTransport.vorticity (fun x => -Ω₀ x) RN XN
  let M := BoundedEulerTransport.vorticity Ω₀ R X
  let P := BoundedEulerTransport.vorticity Ωplus₀ RP XP
  have hN := ConstructedCanonicalTagData.canonicalFlow hΩ₁.neg hΩTop.neg hsN hXN
  have hNtr := BoundedEulerTransport.exactTransport hΩ₁.neg hΩTop.neg hsN hXN
  have hNzero : N 0=(fun x => -Ω₀ x) :=
    BoundedEulerTransport.initial_vorticity hΩ₁.neg hΩTop.neg hsN hXN
  have hNASM : AEStronglyMeasurable (Function.uncurry N)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) := by
    have hh := BoundedEulerTransport.vorticity_measurable hΩ₁.neg hΩTop.neg hsN hXN
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod,
      Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hP := ConstructedCanonicalTagData.canonicalFlow hPlus₁ hPlusTop hsP hXP
  have hPtr := BoundedEulerTransport.exactTransport hPlus₁ hPlusTop hsP hXP
  have hPASM : AEStronglyMeasurable (Function.uncurry P)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) := by
    have hh := BoundedEulerTransport.vorticity_measurable hPlus₁ hPlusTop hsP hXP
    rwa [Flow.spacetimeVolume_eq_restrictedTime_prod,
      Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hRef := ReflectedCanonicalTransport.canonical_properties (by norm_num : (0 : ℝ) ≤ 1)
    hN hNtr hΩ₁.neg hΩTop.neg
  have hRefASM : AEStronglyMeasurable
      (Function.uncurry (ReflectedCanonicalTransport.vorticity 1 N))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)) :=
    (ReflectedCanonicalTransport.aestronglyMeasurable hNASM).neg
  have hPrefixEnd : ReflectedCanonicalTransport.vorticity 1 N 1=Ω₀ := by
    funext x
    change -N (1-1) x=Ω₀ x
    rw [sub_self,hNzero]
    exact neg_neg _
  have hTrace : (fun x => -N 0 x)=M 0 := by
    change (fun x => -N 0 x)=BoundedEulerTransport.vorticity Ω₀ R X 0
    rw [hNzero,hMzero]
    funext x
    exact neg_neg _
  have hQ := CanonicalConcatenatedTransport.regularFlow (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) hM hP
  have hQtr := Flow.ConcatenatedIntervalFlow.exactTransport (by norm_num : (0 : ℝ) ≤ 1)
    hM hMtr hPtr he.1
  have hQASM := CanonicalConcatenatedTransport.aestronglyMeasurable_density hMASM hPASM
  have hBig := CanonicalConcatenatedTransport.regularFlow (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1+1) hRef.2.1 hQ
  have hJoin : Ω₀ =ᵐ[volume] ReflectedCanonicalTransport.vorticity 1 N 1 :=
    Eventually.of_forall (fun x => (congrFun hPrefixEnd x).symm)
  have hBigTr := Flow.ConcatenatedIntervalFlow.exactTransport (by norm_num : (0 : ℝ) ≤ 1)
    hRef.2.1 hRef.2.2 hQtr hJoin
  have hBigASM := CanonicalConcatenatedTransport.aestronglyMeasurable_density hRefASM hQASM
  refine ⟨Rt,hRt,he.1,hPlus₁,hPlusTop,hPlusCS,RN,hRN,hsN,XN,hXN,
    RP,hRP,hsP,XP,hXP,?_,?_,?_,?_,?_,?_⟩
  · simpa only [vorticity,forward,inverse,Ωplus₀,show (1 : ℝ)+(1+1)=3 by norm_num] using! hBig
  · simpa only [vorticity,forward,Ωplus₀,show (1 : ℝ)+(1+1)=3 by norm_num] using! hBigTr
  · simpa only [vorticity,show (1 : ℝ)+(1+1)=3 by norm_num] using hBigASM
  · exact (BoundedEulerTransport.memLp_vorticity hΩ₁.neg hΩTop.neg hsN hXN 1 1 (by norm_num)).neg
  · exact (BoundedEulerTransport.memLp_vorticity hΩ₁.neg hΩTop.neg hsN hXN ⊤ 1 (by norm_num)).neg
  · exact fun t ht => middle_eq hTrace t ht

end EulerLean.Euler.PreservedMiddleCanonicalHistory
