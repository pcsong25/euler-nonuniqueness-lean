import EulerLean.Patch.OriginalJointTaggedConfiguration
import EulerLean.Patch.OriginalOrdinaryArcStages
import Mathlib.Topology.Maps.Proper.Basic

/-! The measured outgoing section on each compact arc is unique in a
fixed compact normalized time interval. Its physical time varies
continuously with the original shooting parameter and entry time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredSectionContinuity
open Set Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open ClusterCorrectedTransport SourceNormalizationJetsC1 OriginalOrdinaryArcStages
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

private theorem continuous_level {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : X×Y→ℝ) (hf : Continuous f) (g : X→Y) (h : ℝ)
    (hg : ∀ x y,f (x,y)=h ↔ y=g x) : Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro D hD
  have hGraph : IsClosed {z:X×Y|f z=h} := isClosed_eq hf continuous_const
  have hEq : g ⁻¹' D=Prod.fst '' ({z:X×Y|f z=h}∩Prod.snd ⁻¹' D) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,g x),⟨(hg _ _).2 rfl,hx⟩,rfl⟩
    · rintro ⟨⟨w,y⟩,⟨hw,hy⟩,rfl⟩
      exact (hg w y).1 hw ▸ hy
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ (hGraph.inter (hD.preimage continuous_snd))

/-- The literal centered radius at native time s of an original arc. -/
def measuredRadius (q L ta : ℝ) (n : ℕ) (μ : Fin 4→ℝ→Plane→ℝ) (s : ℝ) : ℝ :=
  let ν := SourceNormalizationExteriorC1.components ta (tau q L n) (d q L n) μ
  SourceSectionRadius.radius (fun i=>centers ν i s-SourceRigidResidual.mean (fun j=>centers ν j s))

theorem from_full_arcs {X : Type*} [TopologicalSpace X]
    {q L B δ rn ap Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K Rp Cp Cg target : ℝ}
    {N k : ℕ} {hq₀ : 1<q} (hq : 3≤q) (hk : k+1≤N) (hbTa : b<Ta) (hFull : Ta+b≤Tplus)
    (p : Parameters q L B N) (u uRef : ℝ→VortexState) (qSection : Circle)
    {e : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e) (ψ ta θ T : X→ℝ)
    (hψ : Continuous ψ) (hta : Continuous ta) (hta₀ : ∀ x,0≤ta x)
    (hUnit : ∀ x,time (ta x) (tau q L (k+1)) Tplus≤1) :
    let n := k+1
    let τ := tau q L n
    let μ := fun x=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e (ψ x)
    (∀ x,FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target (T x) (ta x) (θ x) uRef u qSection N k (e (ψ x)).vorticity (μ x)) →
    ∃ sout : X→ℝ,Continuous sout ∧ Continuous (fun x=>time (ta x) τ (sout x)) ∧ ∀ x,
      sout x∈Ioo (Ta-b) (Ta+b) ∧ measuredRadius q L (ta x) n (μ x n) (sout x)=8*K^2 ∧
      (∃ speed>0,HasDerivAt (measuredRadius q L (ta x) n (μ x n)) speed (sout x)) ∧
      (∀ s∈Icc (0:ℝ) (Ta+b),measuredRadius q L (ta x) n (μ x n) s=8*K^2 ↔ s=sout x) := by
  dsimp only
  intro hData
  let n : Fin (N+1) := ⟨k+1,Nat.lt_succ_of_le hk⟩
  let τ := tau q L n
  let μ := fun x=>TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e (ψ x)
  let J := Icc (0:ℝ) (Ta+b)
  let clock := fun z:X×J=>time (ta z.1) τ z.2
  have hτ := tau_pos q L n
  have hc (z:X×J) : clock z∈Icc (0:ℝ) 1 :=
    ⟨add_nonneg (hta₀ z.1) (mul_nonneg hτ.le z.2.2.1),
      (add_le_add (le_refl (ta z.1)) (mul_le_mul_of_nonneg_left (z.2.2.2.trans hFull) hτ.le)).trans (hUnit z.1)⟩
  let path := fun z:X×J=>(ψ z.1,(⟨clock z,hc z⟩:Icc (0:ℝ) 1))
  have hclock : Continuous clock :=
    (hta.comp continuous_fst).add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hPath : Continuous path := (hψ.comp continuous_fst).prodMk (hclock.subtype_mk hc)
  let Y := fun (z:ℝ×Icc (0:ℝ) 1) (i:Fin 4)=>center (density (d q L n) 1
    (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e z.1 n i z.2))
  have hY : Continuous Y := @OriginalJointTaggedConfiguration.continuous_centers q L B N hq₀ hq p (u 0) e hTag n
  let y := Y ∘ path
  have hy : Continuous y := hY.comp hPath
  have hMean : Continuous SourceRigidResidual.mean := by unfold SourceRigidResidual.mean Vortex.centroid;fun_prop
  let f := fun z:X×J=>measuredRadius q L (ta z.1) n (μ z.1 n) z.2
  have hf : Continuous f := by
    let Yc := fun (z:X×J) (i:Fin 4)=>y z i-SourceRigidResidual.mean (y z)
    have hYc : Continuous Yc := continuous_pi (fun i=>((continuous_apply i).comp hy).sub (hMean.comp hy))
    exact SourceSectionRadius.continuous_radius.comp hYc
  have section_at (x:X) : ∃ s∈Ioo (Ta-b) (Ta+b),measuredRadius q L (ta x) n (μ x n) s=8*K^2 ∧
      (∃ speed>0,HasDerivAt (measuredRadius q L (ta x) n (μ x n)) speed s) ∧
      ∀ z∈J,measuredRadius q L (ta x) n (μ x n) z=8*K^2 → z=s := by
    obtain ⟨s,hs,hr,hv,hu,_⟩ := (hData x).2.2
    exact ⟨s,hs,hr,hv,hu⟩
  choose s hs hr hv hu using section_at
  let g := fun x=>(⟨s x,⟨(sub_nonneg.mpr hbTa.le).trans (hs x).1.le,(hs x).2.le⟩⟩:J)
  have hRoot (x:X) (y:J) : f (x,y)=8*K^2 ↔ y=g x := by
    constructor
    · intro hy
      exact Subtype.ext (hu x y y.2 hy)
    · rintro rfl
      exact hr x
  have hCont := continuous_level f hf g (8*K^2) hRoot
  have hNative : Continuous s := continuous_subtype_val.comp hCont
  refine ⟨s,hNative,hta.add (continuous_const.mul hNative),?_⟩
  intro x
  refine ⟨hs x,hr x,hv x,?_⟩
  intro z hz
  exact ⟨hu x z hz,fun h=>h ▸ hr x⟩

end EulerLean.Patch.OriginalMeasuredSectionContinuity
