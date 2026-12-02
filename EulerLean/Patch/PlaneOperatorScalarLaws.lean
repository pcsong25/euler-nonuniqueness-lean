import EulerLean.Patch.OffSourceGradientOperatorRows

/-!
# Finite scalar reconstruction of real plane-operator transport laws

A real plane operator is reconstructed from its columns at1 and I,
and each complex column from its real and imaginary parts. Actual
scalar rate integrability therefore gives genuine operator-valued rate
integrability before any operator FTC is asserted. Four scalar AC and
interior derivative laws, on one finite intersection of conull sets,
give the original operator curve's AC and actual interior derivative.
Scalar FTC for all tests then gives the operator FTC at every closed time.

This is a finite-dimensional calculus transfer, not an assumed PDE law.
The source application derives all scalar hypotheses from the actual RLF
and exact transport in OffSourceGradientTransport. It does not infer
C1 or C-infinity regularity from a.e. derivatives.
-/

noncomputable section
namespace EulerLean.Patch.PlaneOperatorScalarLaws
open Set Filter MeasureTheory Euler OffSourceGradientOperatorRows
open scoped Topology

theorem of_scalar_laws {T : ℝ} (hT : 0 ≤ T)
    (G R : ℝ → Plane →L[ℝ] Plane)
    (q r : (Plane →L[ℝ] ℝ) → Plane → ℝ → ℝ)
    (hG : ∀ t ∈ Icc (0:ℝ) T, ∀ L v, L (G t v)=q L v t)
    (hR : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T), ∀ L v, L (R t v)=r L v t)
    (hqAC : ∀ L v, AbsolutelyContinuousOnInterval (q L v) 0 T)
    (hrI : ∀ L v, Integrable (r L v) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (hqD : ∀ L v, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      HasDerivAt (q L v) (r L v t) t)
    (hqFTC : ∀ L v, ∀ t ∈ Icc (0:ℝ) T, q L v t=q L v 0+∫ s in 0..t, r L v s) :
    Integrable R ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval G 0 T ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T), HasDerivAt G (R t) t) ∧
      ∀ t ∈ Icc (0:ℝ) T, G t=G 0+∫ s in 0..t, R s := by
  let cm (v : Plane) (t : ℝ) := Complex.equivRealProdCLM.symm (q Complex.reCLM v t,q Complex.imCLM v t)
  let cr (v : Plane) (t : ℝ) := Complex.equivRealProdCLM.symm (r Complex.reCLM v t,r Complex.imCLM v t)
  let Q (t : ℝ) := columns (cm 1 t,cm Complex.I t)
  let S (t : ℝ) := columns (cr 1 t,cr Complex.I t)
  have hcm (v : Plane) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : cm v t=G t v := by
    dsimp only [cm]
    rw [←hG t ht Complex.reCLM v,←hG t ht Complex.imCLM v]
    exact Complex.equivRealProdCLM.symm_apply_apply _
  have hQ (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : Q t=G t := by
    dsimp only [Q]
    rw [hcm 1 t ht,hcm Complex.I t ht,columns_reconstruct]
  have hSeq : S =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] R := by
    filter_upwards [hR] with t ht
    have hcr (v : Plane) : cr v t=R t v := by
      dsimp only [cr]
      rw [←ht Complex.reCLM v,←ht Complex.imCLM v]
      exact Complex.equivRealProdCLM.symm_apply_apply _
    dsimp only [S]
    rw [hcr 1,hcr Complex.I,columns_reconstruct]
  have hcrI (v : Plane) : Integrable (cr v) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.integrable_comp
      ((hrI Complex.reCLM v).prodMk (hrI Complex.imCLM v))
  have hRI : Integrable R ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (columns.integrable_comp ((hcrI 1).prodMk (hcrI Complex.I))).congr hSeq
  have hcmAC (v : Plane) : AbsolutelyContinuousOnInterval (cm v) 0 T :=
    Euler.absolutelyContinuousOnInterval_comp_lipschitz
      (absolutelyContinuousOnInterval_prodMk (hqAC Complex.reCLM v) (hqAC Complex.imCLM v))
      Complex.equivRealProdCLM.symm.lipschitz
  have hQAC : AbsolutelyContinuousOnInterval Q 0 T :=
    Euler.absolutelyContinuousOnInterval_comp_lipschitz
      (absolutelyContinuousOnInterval_prodMk (hcmAC 1) (hcmAC Complex.I)) columns.lipschitz
  refine ⟨hRI,TransportMoment.absolutelyContinuousOnInterval_congr hQAC ?_, ?_, ?_⟩
  · intro t ht
    exact hQ t (by simpa only [uIcc_of_le hT] using ht)
  · filter_upwards [hqD Complex.reCLM 1,hqD Complex.imCLM 1,hqD Complex.reCLM Complex.I,
      hqD Complex.imCLM Complex.I,
      hSeq.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hr1 hi1 hrI hiI hs ht
    have hd1 := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hr1.prodMk hi1)
    have hdI := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hrI.prodMk hiI)
    have hdQ := columns.hasFDerivAt.comp_hasDerivAt t (hd1.prodMk hdI)
    change HasDerivAt Q (S t) t at hdQ
    rw [hs] at hdQ
    apply hdQ.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hQ s hs).symm
  · intro t ht
    have hintR : IntervalIntegrable R volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hRI
    have htRI : IntervalIntegrable R volume 0 t := hintR.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
    have hSub : uIoc (0:ℝ) t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2)
    have hTest (L : Plane →L[ℝ] ℝ) (v : Plane) : L (G t v)=L ((G 0+∫ s in 0..t, R s) v) := by
      have hf := hqFTC L v t ht
      have hInt : (∫ s in 0..t, r L v s)=L ((∫ s in 0..t, R s) v) := by
        let ev : (Plane →L[ℝ] Plane) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ Plane v)
        calc
          _ = ∫ s in 0..t, ev (R s) :=
            intervalIntegral.integral_congr_ae_restrict
              ((hR.mono fun s hs => (hs L v).symm).filter_mono
                (ae_mono (Measure.restrict_mono hSub le_rfl)))
          _ = _ := ev.intervalIntegral_comp_comm htRI
      rw [hInt,←hG t ht L v,←hG 0 ⟨le_rfl,hT⟩ L v] at hf
      simpa only [add_apply,map_add] using hf
    ext v
    apply Complex.ext
    · exact hTest Complex.reCLM v
    · exact hTest Complex.imCLM v

end EulerLean.Patch.PlaneOperatorScalarLaws
