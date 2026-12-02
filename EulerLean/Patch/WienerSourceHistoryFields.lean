/-
Source-only physical field consequences, PDF27 (3.18)--(3.19).
The original endpoint-insensitive histories give actual centroid
continuity and closed-tube derivative bounds before the global observer
and every-order self-field consumers apply to the SAME intrinsic modes.
The observer retains the finer eta^4 Delta term. Physical probability is
literally d^-2 mu(x/d), and the circulation is the SAME signed epsilon*Gamma.
No time regularity, ODE, graph bound, observer identity, physical profile
or derivative estimate is supplied for the compared graphs.
-/
import EulerLean.Patch.WienerSourceContract
import EulerLean.Patch.SourceInteriorNormBounds
import EulerLean.Patch.WienerAdmissibleObserver
import EulerLean.Patch.WienerAdmissibleSelfField

noncomputable section
namespace EulerLean.Patch.WienerSourceHistoryFields
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAdmissibleSelfField
open scoped Topology ENNReal
local notation "E"=>Space ℤ

def Properties {η H ε κ Λ R M C:ℝ} (μ:Fin 2→ℝ→Plane→ℝ)
    (V:Fin 2→ℝ→Plane→Plane) (G:Fin 2→ℝ→E):Prop:=
  let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
    (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
  let D:=fun t=>wienerNorm (κ/2-Λ*t) 1
    (coefficients (weight (κ/4) 1) (G 0 (t/η^2)-G 1 (t/η^2)))
  ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
    ∀t:Icc (0:ℝ) H,
      (∀i,Integrable (fun x:Plane=>μ i t x • V i t x) volume) ∧
      ‖((∫x:Plane,μ 0 t x • V 0 t x)-V 0 t (MaterialDiskForcingTime.firstMoment (μ 0) t))-
        ((∫x:Plane,μ 1 t x • V 1 t x)-V 1 t (MaterialDiskForcingTime.firstMoment (μ 1) t))‖
        ≤C*η^2*(M*D t+η^2*Δ t) ∧
      ∀{d Γ:ℝ},0<d→0<Γ→∀b x:Plane,4*(d*η)≤‖x-b‖→
        let ν:=fun i:Fin 2=>physicalDensity d (μ i t)
        let B:=fun i:Fin 2=>d • MaterialDiskForcingTime.firstMoment (μ i) t
        let u:Plane→Plane:=fun z=>canonicalVelocity (fun y=>(ε*Γ)*ν 0 y) (z+B 0-b)-
          canonicalVelocity (fun y=>(ε*Γ)*ν 1 y) (z+B 1-b)
        (∀i,Integrable (fun y:Plane=>ν i y • y) volume ∧ (∫y:Plane,ν i y • y)=B i) ∧
        Integrable (fun y:Plane=>((ε*Γ)*ν 0 y) • kernel (x+B 0-b-y)) volume ∧
        Integrable (fun y:Plane=>((ε*Γ)*ν 1 y) • kernel (x+B 1-b-y)) volume ∧
        ContDiffAt ℝ (⊤:ℕ∞) u x ∧
        ∀n:ℕ,‖iteratedFDeriv ℝ n u x‖≤SameCenteredAllDerivativeBounds.derivativeConstant n*
          Γ*(d*η)^2/‖x-b‖^(n+3)*D t

theorem fields {T₀ H η ε κ Λ J Q₀ L R M C:ℝ}
    (hT₀:0<T₀) (hH:0≤H) (hHT:H≤T₀) (hη:0<η) (hε:ε^2=1)
    (hκ:0<κ) (hΛ:0≤Λ) (hTime:Λ*H≤κ/4) (hR:0<R) (hηR:η≤R/4)
    (hM:1≤M) (hCap:J*η^2≤1/1024)
    (hCsp:96/R≤C) (hCprod:(96/R)*J≤C)
    {u X Y:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ} {μ₀:Fin 2→Plane→ℝ}
    {V:Fin 2→ℝ→Plane→Plane} {U:Fin 2→Set (ℝ×Plane)} {b₀:Fin 2→Plane}
    (hHistory:∀i,WienerSourceContract.History (T:=T₀) (η:=η) (ε:=ε) (R:=R) (M:=M)
      (u i) (X i) (Y i) (μ i) (μ₀ i) (V i) (U i) (b₀ i))
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (G:Fin 2→ℝ→E)
    (hModes:∀i,∀s∈Icc (0:ℝ) (H/η^2),coefficients (weight (κ/4) 1) (G i s)=
      WienerIntrinsicProfile.modes η (μ i (η^2*s))):
    Properties (η:=η) (H:=H) (ε:=ε) (κ:=κ) (Λ:=Λ) (R:=R) (M:=M) (C:=C) μ V G:=by
  simp only [WienerSourceContract.History,forall_and] at hHistory
  obtain ⟨hflow,hTr,hμ,hSupport,hU,hV,hDiv,hCurl,hTube,hNorm,hfield,hInitial⟩:=hHistory
  have hM0:0≤M:=zero_le_one.trans hM
  have hData (i:Fin 2):=SourceInteriorNormBounds.source_bounds hR hT₀ hM0 hη
    (hflow i) (hTr i) (hInitial i) (hSupport i) (hU i) (hV i) (hTube i) (hNorm i)
  have htOrig (t:ℝ) (ht:t∈Icc (0:ℝ) H):t∈Icc (0:ℝ) T₀:=⟨ht.1,ht.2.trans hHT⟩
  have hClock (t:ℝ):η^2*(t/η^2)=t:=mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hCore (t:Icc (0:ℝ) H):t.val/η^2∈Icc (0:ℝ) (H/η^2):=
    ⟨div_nonneg t.property.1 (sq_nonneg η),
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hη)).mpr t.property.2⟩
  let g:Fin 2→Icc (0:ℝ) H→E:=fun i t=>G i (t/η^2)
  have hPhysicalModes (i:Fin 2) (t:Icc (0:ℝ) H):coefficients (weight (κ/4) 1) (g i t)=
      WienerIntrinsicProfile.modes η (μ i t):=by
    simpa only [g,hClock] using hModes i (t/η^2) (hCore t)
  have hRange:∀t∈Icc (0:ℝ) H,κ/4≤κ/2-Λ*t:=by
    intro t ht
    have hh:=mul_le_mul_of_nonneg_left ht.2 hΛ
    linarith only [hh,hTime]
  have hb (i:Fin 2):ContinuousOn (MaterialDiskForcingTime.firstMoment (μ i)) (Icc 0 H):=
    (hData i).1.mono (Icc_subset_Icc le_rfl hHT)
  have hTubeH (i:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) H):=
    hTube i t (htOrig t ht)
  have hA (i:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) H) (x:Plane)
      (hx:x∈Metric.sphere (MaterialDiskForcingTime.firstMoment (μ i) t) R):
      ‖fderiv ℝ (V i t) x‖≤M:=
    (hData i).2.1 t (htOrig t ht) x (Metric.sphere_subset_closedBall hx)
  have hObs:=WienerAdmissibleObserver.bound hH (by positivity:0≤κ/4) hη hκ hR hηR hM0
    hCap hAd hRange g hPhysicalModes hb hU hV hDiv hCurl hTubeH hA
  have hAbs:|ε|=1:=by
    rcases sq_eq_one_iff.mp hε with he|he <;> simp only [he,abs_one,abs_neg]
  refine ⟨hObs.1,hObs.2.1,?_⟩
  intro t
  have ho:=hObs.2.2 t
  refine ⟨fun i=>(ho.1 i).1,?_,?_⟩
  · have hD:0≤wienerNorm (κ/2-Λ*t) 1 (coefficients (weight (κ/4) 1) (g 0 t-g 1 t)):=
      tsum_nonneg (fun m=>mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
    have hDelta:0≤TranslatedGradientDifference.norm R (V 0) (V 1)
        (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=ENNReal.toReal_nonneg
    have hFirst:=mul_le_mul_of_nonneg_right hCsp (mul_nonneg (sq_nonneg η) (mul_nonneg hM0 hD))
    have hSecond:=mul_le_mul_of_nonneg_right hCprod (mul_nonneg (sq_nonneg η) (mul_nonneg (sq_nonneg η) hDelta))
    have hTotal:=add_le_add hFirst hSecond
    dsimp only [Properties,g] at ho hTotal ⊢
    apply ho.2.trans
    convert hTotal using 1 <;> ring
  · intro d Γ hd hΓ b x hfar
    have hh:=WienerAdmissibleSelfField.bounds (by positivity:0≤κ/4) hη hκ hCap hAd hRange g hPhysicalModes
      t hd (ε*Γ) b x hfar
    simpa only [abs_mul,hAbs,abs_of_pos hΓ,one_mul,g] using hh

end EulerLean.Patch.WienerSourceHistoryFields
