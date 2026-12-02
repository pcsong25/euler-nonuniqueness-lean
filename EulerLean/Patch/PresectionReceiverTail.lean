import EulerLean.Patch.PresectionDonorMoments
import EulerLean.Scales.PresectionTailWeights

/-! Printed pp. 44–45, 48 and 55. Original physical tail before the
adjacent outgoing section, allowing the deeper sections to occur at
different physical times. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PresectionReceiverTail
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open HierarchyQuietSelectedNeutralUpperC1 MatchedOutgoingNeutralEnvelopes
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedSpace

/-- Physical diameter and component cores up to a single query. This
condition covers both the saddle box and the bounded connecting arc. -/
def CompactThrough (q L C t : ℝ) (j : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  (∀ s ∈ Icc (0:ℝ) t, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
    x ∉ Metric.closedBall (center (μ j i s)) (d q L j) → μ j i s x=0) ∧
  ∀ s ∈ Icc (0:ℝ) t, ∀ i l, ‖center (μ j i s)-center (μ j l s)‖ ≤ 2*C*d q L j

/-- A single deeper donor's actual outgoing stage covers the query,
at its own native elapsed time. Its earlier clock stays in the full-age
impulse equation. -/
def OutgoingAt (q L δ C K t : ℝ) (N m : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : Prop :=
  ∃ (T ta sout S E rn ap Rp Cp Cg Tplus Clocal v : ℝ) (u : ℝ → VortexState) (rot : Circle),
    let τ := tau q L (m+1)
    let te := time ta τ sout
    T ≤ 1 ∧ 0 ≤ ta ∧ 0 ≤ sout ∧ Rp ≤ 2 ∧ 0 ≤ Clocal ∧ Clocal ≤ C ∧ te+τ*S ≤ T ∧
    v ∈ Icc (0:ℝ) S ∧ time te τ v=t ∧
    OutgoingStageData q L T te S rn ap Rp Cp Cg K E N (m+1) Ω μ u rot ∧
    FullAgeImpulseData T q L δ Tplus Clocal K ta sout S N m Ω μ

private theorem from_compact {q L B δ C K t : ℝ} {N m : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hK : 16 ≤ K) (hC : 0 ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : m+1 ≤ N)
    (p : Parameters q L B N) (v : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v e) (ψ : ℝ) (Z : ℝ → Plane) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let j := m+1
    (∀ s ∈ Icc (0:ℝ) t, ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z s+(R L k:Plane)) (δ*R L k) → μ k i s x=0) →
    CompactThrough q L C t j μ →
    groupedCost μ j t ≤ costCoefficient C K*(d q L j)^2 ∧
    ‖impulse q L μ j t‖ ≤ impulseCoefficient C K*h L^beta q*R L m^(nu q-3)*(Gamma q L j*(d q L j)^2*t) := by
  dsimp only
  intro hMacro hc
  obtain ⟨_,hB,hI⟩ := (PresectionDonorMoments.compact hq hL hScale hδ hδmax hC ht.1 ht.2 hm
    p v he ψ Z hMacro hc.1 hc.2).2 t ⟨ht.1,le_rfl⟩
  have hCoef : 12*C^2+4 ≤ costCoefficient C K :=
    ((le_max_right (52:ℝ) _).trans (le_max_left _ _)).trans (coefficients (Cgeometry:=C) hK).2.2.2
  refine ⟨hB.trans (mul_le_mul_of_nonneg_right hCoef (sq_nonneg _)),hI.trans ?_⟩
  have hγ := Gamma_pos q L (m+1)
  have hf := Real.rpow_pos_of_pos (h_pos L) (beta q)
  have hr := Real.rpow_pos_of_pos (R_pos L m) (nu q-3)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hCoef (by positivity : 0 ≤ 256*Real.exp 64)) hf.le) hr.le)
    (mul_nonneg (mul_nonneg hγ.le (sq_nonneg _)) ht.1)

private theorem from_outgoing {q L B δ C K t : ℝ} {N m : ℕ} {hq₀ : 1 < q}
    (hK : 16 ≤ K) (hm : m+1 ≤ N)
    (p : Parameters q L B N) (v₀ : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v₀ e) (ψ : ℝ) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
    let j := m+1
    OutgoingAt q L δ C K t N m (e ψ).vorticity μ →
    groupedCost μ j t ≤ costCoefficient C K*((d q L j)^2+Gamma q L j*t) ∧
    ‖impulse q L μ j t‖ ≤ impulseCoefficient C K*h L^beta q*R L m^(nu q-3)*
      (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2) := by
  dsimp only
  rintro ⟨T,ta,sout,S,E,rn,ap,Rp,Cp,Cg,Tplus,Clocal,v,u,rot,hT,hta,hso,hR,hC₀,hC,hEnd,hv,hTime,hOut,hFull⟩
  have hh := outgoing_at_time hm hT hK hR hta hso hEnd p v₀ he ψ u rot hOut hFull v hv
  dsimp only at hh
  rw [hTime] at hh
  obtain ⟨hCB,hCI⟩ := ActivatedDeepGradientTails.coefficients_mono (K:=K) hC₀ hC
  have ht := hh.1.1
  have hγ := Gamma_pos q L (m+1)
  have hf := Real.rpow_pos_of_pos (h_pos L) (beta q)
  have hr := Real.rpow_pos_of_pos (R_pos L m) (nu q-3)
  exact ⟨hh.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCB (by positivity)),hh.2.2.2.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCI hf.le) hr.le)
      (by positivity))⟩

/-- The two weighted sums, three physical field orders, and the actual
spatial jets on every coarser observation ball. The adjacent donor
is still compact. Each deeper donor may be compact or already outgoing
at this query, independently of when the others entered their sections. -/
theorem at_time {q L B δ C K t : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hK : 16 ≤ K) (hC : 0 ≤ C)
    (ht : t ∈ Icc (0:ℝ) 1) (hn : n+1 ≤ N)
    (p : Parameters q L B N) (v₀ : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v₀ ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v₀ e) (ψ : ℝ) (Z : ℝ → Plane) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
    let Ω := (e ψ).vorticity
    let J := Finset.Ico (n+1) (N+1)
    let U := HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    let τ := tau q L n
    let Rn := R L n
    let ε := epsilon q L n
    let s := t/τ
    let r := timeRatio q L n
    let r' := tau q L (n+2)/τ
    let G := radialRatio L (n+1)^(2*nu q)
    let H := radialRatio L n^(nu q-3)*G
    let DI := impulseCoefficient C K*ε*(positionRatio q L n)^2*(r*s+2*H*(r'*s+s^2))
    let DB := costCoefficient C K*ε*(r+2*G*(r'+s))
    (∀ w ∈ Icc (0:ℝ) t, ∀ k ≤ N, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z w+(R L k:Plane)) (δ*R L k) → μ k i w x=0) →
    CompactThrough q L C t (n+1) μ →
    (∀ m, n+1 ≤ m → m+1 ≤ N → CompactThrough q L C t (m+1) μ ∨ OutgoingAt q L δ C K t N m Ω μ) →
    (τ/Rn^3)*(∑ j ∈ J, ‖impulse q L μ j t‖) ≤ DI ∧
    (τ/Rn^4)*(∑ j ∈ J, Gamma q L j*groupedCost μ j t) ≤ DB ∧
    ActivatedLargerObserverTailBounds.tailWeight q L t N n μ ≤ 16*DI+96*DB ∧
    ∀ k ≤ n, ∀ x ∈ Metric.closedBall (Z t+(R L k:Plane)) (2*δ*R L k),
      HasFDerivAt U (fderiv ℝ U x) x ∧ HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      (τ/Rn)*‖U x‖ ≤ 4*DI+16*DB ∧ τ*‖fderiv ℝ U x‖ ≤ 16*DI+96*DB ∧
      (τ*Rn)*‖fderiv ℝ (fderiv ℝ U) x‖ ≤ 96*DI+768*DB := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v₀ e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v₀ ψ
  intro hMacro hAdj hMix
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=C) hK
  obtain ⟨hBa,hIa⟩ := from_compact hq hL hScale hδ hδmax hK hC ht hn p v₀ he ψ Z hMacro hAdj
  have hDeep (j : ℕ) (hj : j ∈ Finset.Ico (n+2) (N+1)) :
      groupedCost μ j t ≤ costCoefficient C K*((d q L j)^2+Gamma q L j*t) ∧
      ‖impulse q L μ j t‖ ≤ impulseCoefficient C K*h L^beta q*R L (j-1)^(nu q-3)*
        (Gamma q L j*(d q L j)^2*t+(Gamma q L j)^2*t^2) := by
    obtain ⟨hjlo,hjhi⟩ := Finset.mem_Ico.mp hj
    cases j with
    | zero => omega
    | succ m =>
      have hmN : m+1 ≤ N := by omega
      rcases hMix m (by omega) hmN with hc | ho
      · obtain ⟨hb,hi⟩ := from_compact hq hL hScale hδ hδmax hK hC ht hmN p v₀ he ψ Z hMacro hc
        have hγ := Gamma_pos q L (m+1)
        have hf := Real.rpow_pos_of_pos (h_pos L) (beta q)
        have hr := Real.rpow_pos_of_pos (R_pos L m) (nu q-3)
        have htc := mul_nonneg hγ.le ht.1
        exact ⟨hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htc) hCB),
          hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity))⟩
      · exact from_outgoing hK hmN p v₀ he ψ ho
  obtain ⟨hi,hb⟩ := PresectionTailWeights.bounds hq hL hCI hCB ht.1 hn
    (fun j => ‖impulse q L μ j t‖) (fun j => groupedCost μ j t) hIa hBa (fun j hj => (hDeep j hj).2) (fun j hj => (hDeep j hj).1)
  refine ⟨hi,hb,?_,?_⟩
  · unfold ActivatedLargerObserverTailBounds.tailWeight
    linarith only [hi,hb]
  intro k hkn x hx
  obtain ⟨hFlow,_,_,_,_,hTr,hInitial,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v₀ he ψ
  have hField := HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ.le hδmax hkn hFlow μ μ₀
    (fun j _ i => hTr j i) (fun j hj i => (hInitial j hj i).1) (fun j hj i => (hInitial j hj i).2.1)
    (fun j hj i => (hInitial j hj i).2.2.1) (fun j hj i => (hInitial j hj i).2.2.2.1)
    t ht (Z t) x (hMacro t ⟨ht.1,le_rfl⟩) hx
  obtain ⟨hSpatial,_,_,hV,hD,hH⟩ := hField
  obtain ⟨_,_,_,_,_,_,_,_,_,hFD,hHD,_,_⟩ := hSpatial
  refine ⟨hFD.differentiableAt.hasFDerivAt,hHD.differentiableAt.hasFDerivAt,?_,?_,?_⟩
  · exact hV.trans (by
    simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using
      (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (4:ℝ))) (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (16:ℝ)))))
  · exact hD.trans (by
    simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using
      (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (16:ℝ))) (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (96:ℝ)))))
  · exact hH.trans (by
    simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using
      (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (96:ℝ))) (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (768:ℝ)))))

end EulerLean.Patch.PresectionReceiverTail
