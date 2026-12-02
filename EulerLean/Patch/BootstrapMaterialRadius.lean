import EulerLean.Patch.BootstrapFiniteMaterial
import EulerLean.Euler.FiniteDiskEulerContinuity

/-! Exact compact-image monitors for the open physical support guards. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMaterialRadius
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open scoped ENNReal Topology

private theorem forward_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2):
    Continuous (fun p:Icc (0:ℝ) 1×Plane=>CanonicalRegularFlow.forward (h.evolution mode).vorticity p.1 p.2):=by
  let e:=h.evolution mode
  have h1:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop:=OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hv:StrongLpPath e.vorticity 3 (by norm_num) volume:=by
    simpa only [ENNReal.ofReal_ofNat] using e.vorticity_l1.interpolate_one (by norm_num:(1:ℝ)<3) h3 e.vorticity_lp
  have hn:=EvolutionCanonicalFlow.norm_bounds e h1 hTop
  exact (continuous_canonical_forward_inverse e.vorticity_l1 hv
    (fun t ht=>(hn t ht).1) (fun t ht=>(hn t ht).2.le)).1

/-- The supremum ranges over the actual original closed material disk. -/
def radius {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (mode:Fin 2) (n:ℕ) (i:Fin 4) (b:ℝ→Plane) (t:ℝ):ℝ:=
  sSup ((fun y:Metric.closedBall (h.initialCenters mode n i) (a q L n)=>
    ‖CanonicalRegularFlow.forward (h.evolution mode).vorticity t y-b t‖) '' univ)

/-- Any continuous moving physical center gives a continuous literal
material radius on the entire original unit interval. -/
theorem continuous_radius {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (b:ℝ→Plane)
    (hb:ContinuousOn b (Icc (0:ℝ) 1)):
    ContinuousOn (radius h mode n i b) (Icc (0:ℝ) 1):=by
  let K:=Metric.closedBall (h.initialCenters mode n i) (a q L n)
  let :CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hF:=forward_continuous h h3 mode
  have hb':Continuous (fun t:Icc (0:ℝ) 1=>b t):=continuousOn_iff_continuous_domRestrict.mp hb
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((isCompact_univ:IsCompact (Set.univ:Set K)).continuous_sSup
      ((hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
        (hb'.comp continuous_fst)).norm)

/-- The OPEN essential-carrier condition is exactly a STRICT bound for
this continuous maximum. No AE closed carrier is mistaken for openness. -/
theorem support_ball_iff {q L t R:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (b:ℝ→Plane) (ht:t∈Icc (0:ℝ) 1):
    SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆ Metric.ball (b t) R ↔
      radius h mode n i b t<R:=by
  let K:=Metric.closedBall (h.initialCenters mode n i) (a q L n)
  let :CompactSpace K:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hF:=forward_continuous h h3 mode
  have hc:Continuous (fun y:K=>‖CanonicalRegularFlow.forward (h.evolution mode).vorticity t y-b t‖):=
    ((hF.comp ((continuous_const:Continuous (fun _:K=>(⟨t,ht⟩:Icc (0:ℝ) 1))).prodMk
      continuous_subtype_val)).sub (continuous_const:Continuous (fun _:K=>b t))).norm
  have hn:(univ:Set K).Nonempty:=⟨⟨h.initialCenters mode n i,by simp [K,(a_pos q L n).le]⟩,mem_univ _⟩
  rw [radius,(isCompact_univ:IsCompact (univ:Set K)).sSup_lt_iff_of_continuous hn hc.continuousOn]
  rw [disk_image h h3 mode n i ht]
  constructor
  · intro hs y _
    have hy:=hs (mem_image_of_mem _ y.property)
    simpa only [Metric.mem_ball,dist_eq_norm] using hy
  · intro hs x hx
    obtain ⟨y,hy,rfl⟩:=hx
    have hh:=hs ⟨y,hy⟩ (mem_univ _)
    simpa only [Metric.mem_ball,dist_eq_norm] using hh

/-- The real centroid needs no additional continuity hypothesis. -/
theorem core_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (radius h mode n i (fun t=>CorrectedEnergyStatic.center (tags h mode n i t)))
      (Icc (0:ℝ) 1):=by
  have hc:=FiniteDiskEulerContinuity.continuous_tag_moment h3 (h.evolution mode)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    (tag_transport h mode n i) (show Continuous (fun x:Plane=>x) from continuous_id)
  exact continuous_radius h h3 mode n i _ (continuousOn_iff_continuous_domRestrict.mpr hc)

/-- The actual canonical reference ODE supplies the macro-center path. -/
theorem macro_continuous {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (radius h mode n i (fun t=>reference h mode t+(R L n:Plane))) (Icc (0:ℝ) 1):=by
  have one:=on_unit h h3 mode
  have hRef:=TransportedCanonicalReference.bounds (q:=(3:ℝ)) zero_lt_one (by norm_num)
    one.1 one.2.1 (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤) (le_refl _)
  exact continuous_radius h h3 mode n i _ (hRef.1.continuous.continuousOn.add continuousOn_const)

/-- A genuine strict essential carrier persists on a neighborhood inside
the original unit interval, also at time zero and one. -/
theorem support_persists {q L t:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (b:ℝ→Plane) (r:ℝ→ℝ)
    (hb:ContinuousOn b (Icc (0:ℝ) 1)) (hr:ContinuousOn r (Icc (0:ℝ) 1))
    (ht:t∈Icc (0:ℝ) 1)
    (hs:SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆ Metric.ball (b t) (r t)):
    ∀ᶠu in 𝓝[Icc (0:ℝ) 1] t,
      SourceEssentialSupport.essentialSupport (tags h mode n i u) ⊆ Metric.ball (b u) (r u):=by
  have hlt:radius h mode n i b t<r t:=(support_ball_iff h h3 mode n i b ht).mp hs
  have he:=((continuous_radius h h3 mode n i b hb) t ht).eventually_lt (hr t ht) hlt
  filter_upwards [he,self_mem_nhdsWithin] with u hu hut
  exact (support_ball_iff h h3 mode n i b hut).mpr hu

end EulerLean.Patch.BootstrapMaterialRadius
