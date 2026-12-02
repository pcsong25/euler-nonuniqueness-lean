import EulerLean.Euler.WeakGradientMollification

/-!
# Genuine quantitative relative kinetic-work bound

Source PDF87, the Holder/interpolation step before the energy Osgood
argument. For every finite real q>1, an actual operator field in Lq and
an actual relative velocity in L2 and Linfinity give genuine work L1 and

 abs integral <J[w],w> <= Nq(J)*N2(w)^(2-2/q)*Ntop(w)^(2/q).

The needed conjugate power of the original velocity is proved to belong
to L(q/(q-1)) from its actual L2 membership; its norm identity is genuine.
True Holder product integrability and the finite essential top bound
precede domination of the actual operator work. No intermediate Lp
membership, product integrability, work estimate or PDE/energy oracle is
an input. The statement retains the ORIGINAL J and w representatives.
All raw ENNReal finiteness guards are used before real norm comparison.
The rough identity/time-energy law and CZ bounds are separate applications.
-/
noncomputable section
namespace EulerLean.Euler.RelativeWorkBound
open Set Filter MeasureTheory
open scoped Topology ENNReal

lemma power_mem {q:ℝ} (hq:1<q) {w:Plane→Plane} (hw:MemLp w 2 volume):
    MemLp (fun x=>‖w x‖^(2-2/q)) (ENNReal.ofReal (Real.conjExponent q)) volume:=by
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hθ:0<2-2/q:=by apply sub_pos.mpr; exact (div_lt_iff₀ hq0).mpr (by linarith)
  have he:2/ENNReal.ofReal (2-2/q)=ENNReal.ofReal (Real.conjExponent q):=by
    rw [show (2:ENNReal)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_div_of_pos hθ]
    congr 1
    unfold Real.conjExponent
    field_simp
  have hh:=hw.norm_rpow_div (ENNReal.ofReal (2-2/q))
  simpa only [ENNReal.toReal_ofReal hθ.le,he] using hh


lemma power_norm {q:ℝ} (hq:1<q) (w:Plane→Plane):
    (eLpNorm (fun x=>‖w x‖^(2-2/q)) (ENNReal.ofReal (Real.conjExponent q)) volume).toReal=
      (eLpNorm w 2 volume).toReal^(2-2/q):=by
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hθ:0<2-2/q:=by apply sub_pos.mpr; exact (div_lt_iff₀ hq0).mpr (by linarith)
  have hr:0<Real.conjExponent q:=div_pos hq0 (sub_pos.mpr hq)
  have he:ENNReal.ofReal (Real.conjExponent q)*ENNReal.ofReal (2-2/q)=2:=by
    rw [←ENNReal.ofReal_mul hr.le]
    have hh:Real.conjExponent q*(2-2/q)=2:=by
      unfold Real.conjExponent
      field_simp [hq0.ne', (sub_pos.mpr hq).ne']
    rw [hh]
    norm_num
  rw [eLpNorm_norm_rpow w hθ,he,ENNReal.toReal_rpow]

lemma ae_norm_le_top {w:Plane→Plane} (hw:MemLp w ⊤ volume):
    ∀ᵐx∂(volume:Measure Plane),‖w x‖≤(eLpNorm w ⊤ volume).toReal:=by
  have hh:=norm_ae_le_eLpNorm_top_toReal hw.norm
  simpa only [Real.norm_of_nonneg (norm_nonneg _),eLpNorm_norm] using hh


lemma holder_integral {q:ℝ} (hq:1<q) {f g:Plane→ℝ}
    (hf:MemLp f (ENNReal.ofReal q) volume)
    (hg:MemLp g (ENNReal.ofReal (Real.conjExponent q)) volume):
    Integrable (fun x=>f x*g x) volume ∧
    |∫x,f x*g x|≤(eLpNorm f (ENNReal.ofReal q) volume).toReal*
      (eLpNorm g (ENNReal.ofReal (Real.conjExponent q)) volume).toReal:=by
  have :ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (Real.conjExponent q)) 1:=
    (Real.HolderConjugate.conjExponent hq).ennrealOfReal
  have hraw:=eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p:=ENNReal.ofReal q) (q:=ENNReal.ofReal (Real.conjExponent q)) (r:=1) hf.aestronglyMeasurable hg.aestronglyMeasurable
    (fun a b:ℝ=>a*b) (1:NNReal) (Eventually.of_forall (fun x=>by simp only [norm_mul,NNReal.coe_one,one_mul];exact le_rfl))
  refine ⟨hf.integrable_mul hg,?_⟩
  calc
    _ ≤ (eLpNorm (fun x=>f x*g x) 1 volume).toReal := norm_integral_le_eLpNorm_one_toReal _
    _ ≤ _ := by
      rw [←ENNReal.toReal_mul]
      apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      simpa only [ENNReal.coe_one,one_mul] using hraw

theorem work_bound {q:ℝ} (hq:1<q) {J:Plane→Plane→L[ℝ]Plane} {w:Plane→Plane}
    (hJ:MemLp J (ENNReal.ofReal q) volume) (hw:MemLp w 2 volume) (hT:MemLp w ⊤ volume):
    Integrable (fun x=>inner ℝ (J x (w x)) (w x)) volume ∧
    |∫x,inner ℝ (J x (w x)) (w x)|≤
      (eLpNorm J (ENNReal.ofReal q) volume).toReal*
      (eLpNorm w 2 volume).toReal^(2-2/q)*(eLpNorm w ⊤ volume).toReal^(2/q):=by
  have hq0:0<q:=lt_trans zero_lt_one hq
  have hθ:0<2-2/q:=by apply sub_pos.mpr; exact (div_lt_iff₀ hq0).mpr (by linarith)
  have hφ:0<2/q:=div_pos (by norm_num) hq0
  let F (x:Plane):ℝ:=‖w x‖^(2-2/q)
  let C:ℝ:=(eLpNorm w ⊤ volume).toReal^(2/q)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hF:MemLp F (ENNReal.ofReal (Real.conjExponent q)) volume:=power_mem hq hw
  have hHolder:=holder_integral hq hJ.norm hF
  have hMajor:Integrable (fun x=>(‖J x‖*F x)*C) volume:=hHolder.1.mul_const C
  have hpoint:∀ᵐx∂(volume:Measure Plane),
      ‖inner ℝ (J x (w x)) (w x)‖≤(‖J x‖*F x)*C:=by
    filter_upwards [ae_norm_le_top hT] with x hx
    have hbase:‖inner ℝ (J x (w x)) (w x)‖≤‖J x‖*‖w x‖^2:=by
      calc
        _ ≤ ‖J x (w x)‖*‖w x‖:=norm_inner_le_norm _ _
        _ ≤ (‖J x‖*‖w x‖)*‖w x‖:=mul_le_mul_of_nonneg_right ((J x).le_opNorm _) (norm_nonneg _)
        _ = _:=by ring
    have hp:‖w x‖^2=F x*‖w x‖^(2/q):=by
      by_cases hz:‖w x‖=0
      · simp only [F,hz,zero_pow (by omega : (2:ℕ)≠0),Real.zero_rpow hθ.ne',Real.zero_rpow hφ.ne',zero_mul]
      · dsimp only [F]
        rw [←Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
        rw [sub_add_cancel,Real.rpow_two]
    rw [hp] at hbase
    have hh:=Real.rpow_le_rpow (norm_nonneg (w x)) hx hφ.le
    calc
      _ ≤ ‖J x‖*(F x*‖w x‖^(2/q)):=hbase
      _ = (‖J x‖*F x)*‖w x‖^(2/q):=by ring
      _ ≤ (‖J x‖*F x)*C:=mul_le_mul_of_nonneg_left hh (mul_nonneg (norm_nonneg _) (by positivity : 0≤F x))
  have hApp:Continuous (fun p:((Plane→L[ℝ]Plane)×Plane)=>p.1 p.2):=
    continuous_fst.clm_apply continuous_snd
  have hAppM:=hApp.comp_aestronglyMeasurable (hJ.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  have hInner:Continuous (fun p:Plane×Plane=>inner ℝ p.1 p.2):=continuous_fst.inner continuous_snd
  have hM: AEStronglyMeasurable (fun x=>inner ℝ (J x (w x)) (w x)) volume:=
    hInner.comp_aestronglyMeasurable (hAppM.prodMk hw.aestronglyMeasurable)
  refine ⟨hMajor.mono' hM hpoint,?_⟩
  have hbound:=norm_integral_le_of_norm_le hMajor hpoint
  rw [integral_mul_const] at hbound
  have hh:=mul_le_mul_of_nonneg_right ((le_abs_self _).trans hHolder.2) hC
  have hres:=hbound.trans hh
  dsimp only [F,C] at hres
  rw [eLpNorm_norm,power_norm hq w] at hres
  exact hres

end EulerLean.Euler.RelativeWorkBound
