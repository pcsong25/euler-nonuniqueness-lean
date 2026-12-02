import EulerLean.Euler.ForwardFlowCurveLimit
import EulerLean.Foundation.LocalL1Completion

/-!
# One global common-label uniform trajectory limit from actual flow data

The SAME actual approximating RLFs first supply genuinely measurable whole-curve
representatives, common-label temporal Lipschitz bounds and their true initial
positions. Actual Sobolev/logarithmic stability yields uniform evaluation Cauchy
control on every label ball from LOCAL drift convergence, without a limiting
flow. The finite-grid estimate and genuine bounded path-space L1 completion
therefore give compatible WHOLE-sequence limits on all integer balls.

Actual contractive restriction/uniqueness, measurable smallest-ball gluing and
expanding-ball L1 indicators construct ONE global strongly measurable curve map.
Its evaluation is genuinely jointly measurable. ONE strict subsequence converges
to these SAME paths uniformly over ALL physical times on ONE volume-conull set
of labels, retaining the common U-Lipschitz constant and initial position. Every
integer observation ball has actual finite L1 of the UNIFORM trajectory norm.

No local limit compatibility, global label convergence or trajectory regularity
is assumed. No limiting RLF, MP, inverse identity, limiting Euler equation or
ODE drift-composition passage is asserted; those remain separate obligations.
Inverse maps are not assigned the forward temporal Lipschitz bound.
-/

noncomputable section
namespace EulerLean.Euler.GlobalForwardFlowCurveLimit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem exists_limit {T U K : ℝ} (hT : 0≤T) (hU : 0≤U)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane} {Xn Yn : ℕ → ℝ → Plane → Plane}
    (hfn : ∀ n,Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    {q : ℝ} (hq : 1<q)
    (hum : ∀ n,AEStronglyMeasurable (Function.uncurry (un n))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : ∀ n,AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ n,∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hJq : ∀ n,∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 T)),MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n,Integrable (fun t↦(eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hJB : ∀ n,(∫t in Icc 0 T,(eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)≤K)
    (hspeed : ∀ n,∀ᵐ z ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume),‖un n z.1 z.2‖≤U)
    (hlocal : ∀ R>0,∀ n,Integrable (fun z:ℝ×Plane↦‖un n z.1 z.2-v z.1 z.2‖)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) R))))
    (herror : ∀ R>0,Tendsto (fun n↦BackwardFlowConvergence.localError T R (un n) v) atTop (𝓝 0)) :
    ∃ Z : Plane→C(Icc (0:ℝ) T,Plane),StronglyMeasurable Z ∧
      Measurable (fun p:Icc (0:ℝ) T×Plane↦Z p.2 p.1) ∧
      (∀ k:ℕ,MemLp Z 1 (LocalL1Completion.ballMeasure k)) ∧
      ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂volume,
        LipschitzWith U.toNNReal (Z x) ∧ Z x ⟨0,⟨le_rfl,hT⟩⟩=x ∧
        ∀ ε>0,∀ᶠ n in atTop,∀ t:Icc (0:ℝ) T,‖Xn (φ n) t x-Z x t‖<ε := by
  classical
  let : MeasurableSpace C(Icc (0:ℝ) T,Plane) := borel _
  let : BorelSpace C(Icc (0:ℝ) T,Plane) := ⟨rfl⟩
  choose F hFm hFp using fun n↦FlowCurveSelection.exists_curves hT hU (hfn n) (hspeed n)
  let μ (k:ℕ) : Measure Plane := LocalL1Completion.ballMeasure k
  have hfinite (k:ℕ) : IsFiniteMeasure (μ k) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hb (k n:ℕ) : ∀ᵐ x ∂μ k,‖F n x‖≤((k:ℝ)+1)+U*T :=
    FlowCurveSelection.norm_bound_on_ball hT hU (by positivity) ((hFp n).mono fun _ hx↦hx.2)
  have hLip (k n:ℕ) : ∀ᵐ x ∂μ k,LipschitzWith U.toNNReal (F n x) :=
    ((hFp n).mono fun _ hx↦hx.2.1).filter_mono (ae_mono Measure.restrict_le_self)
  have heq (k n:ℕ) : ∀ᵐ x ∂μ k,∀t:Icc (0:ℝ) T,F n x t=Xn n t x :=
    ((hFp n).mono fun _ hx↦hx.1).filter_mono (ae_mono Measure.restrict_le_self)
  have hc (k:ℕ) : ∀ ε>0,∀ η>0,∃ N:ℕ,∀ n≥N,∀ m≥N,∀t:Icc (0:ℝ) T,
      μ k {x | ε<dist (F n x t) (F m x t)}<ENNReal.ofReal η := by
    intro ε hε η hη
    have hR : 0<((k:ℝ)+1)+U*T := by positivity
    obtain ⟨N,hN⟩ := FlowCauchyInMeasure.uniform_cauchy_of_local_convergence hT hU hfn hq
      hum hJm hweak hJq hJNI hJB hspeed (hlocal _ hR) (herror _ hR) ε hε η hη
    refine ⟨N,fun n hn m hm t↦?_⟩
    have he : {x | ε<dist (F n x t) (F m x t)}=ᵐ[μ k]
        {x | ε<‖Xn n t x-Xn m t x‖} := by
      filter_upwards [heq k n,heq k m] with x hx hy
      apply propext
      change (ε<dist (F n x t) (F m x t))↔(ε<‖Xn n t x-Xn m t x‖)
      rw [hx t,hy t,dist_eq_norm]
    rw [measure_congr he]
    exact (hN n hn m hm t t.property).1
  let hf (k n:ℕ) : MemLp (F n) 1 (μ k) := by
    let := hfinite k
    exact BoundedCurveLimit.memLp_one hFm (hb k) n
  have hC (k:ℕ) : CauchySeq (fun n↦(hf k n).toLp (F n)) := by
    let := hfinite k
    exact BoundedCurveLimit.l1_cauchy (by positivity) hFm (hb k)
      (LipschitzCurveCauchy.cauchy_in_measure hU (hLip k) (hc k))
  obtain ⟨Z,hZm,hZ,hZlim⟩ := LocalL1Completion.exists_limit hf hC
  obtain ⟨φ,hφ,hconv⟩ := LocalL1Completion.exists_subsequence hf hZ hZlim
  have hJoint : Measurable (fun p:Icc (0:ℝ) T×Plane↦Z p.2 p.1) := by
    have he : Continuous (fun p:C(Icc (0:ℝ) T,Plane)×Icc (0:ℝ) T↦p.1 p.2) := continuous_eval
    exact he.measurable.comp ((hZm.measurable.comp measurable_snd).prodMk measurable_fst)
  have hAll : ∀ᵐ x ∂volume,∀n,(∀t:Icc (0:ℝ) T,F n x t=Xn n t x) ∧
      LipschitzWith U.toNNReal (F n x) ∧ F n x ⟨0,⟨le_rfl,hT⟩⟩=x := ae_all_iff.mpr hFp
  refine ⟨Z,hZm,hJoint,hZ,φ,hφ,?_⟩
  filter_upwards [hconv,hAll] with x hx hxa
  have hz0 := (continuous_eval_const (⟨0,⟨le_rfl,hT⟩⟩:Icc (0:ℝ) T)).tendsto (Z x) |>.comp hx
  have hinit : Z x ⟨0,⟨le_rfl,hT⟩⟩=x := by
    apply tendsto_nhds_unique hz0
    change Tendsto (fun n↦F (φ n) x ⟨0,⟨le_rfl,hT⟩⟩) atTop (𝓝 x)
    simpa only [(hxa _).2.2] using (tendsto_const_nhds:Tendsto (fun _:ℕ↦x) atTop (𝓝 x))
  have hLipZ : LipschitzWith U.toNNReal (Z x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    have hs := (continuous_eval_const s).tendsto (Z x) |>.comp hx
    have ht := (continuous_eval_const t).tendsto (Z x) |>.comp hx
    exact le_of_tendsto (hs.dist ht) (Eventually.of_forall fun n↦((hxa (φ n)).2.1).dist_le_mul s t)
  refine ⟨hLipZ,hinit,fun ε hε↦?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn t
  have hd : dist (F (φ n) x t) (Z x t)<ε := (ContinuousMap.dist_apply_le_dist t).trans_lt hn
  simpa only [(hxa (φ n)).1 t,dist_eq_norm] using hd

end EulerLean.Euler.GlobalForwardFlowCurveLimit
