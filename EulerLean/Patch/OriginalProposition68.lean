import EulerLean.Patch.OriginalCommonEulerLimit
import EulerLean.Patch.CofinalOriginalDiskLimit

/-! Proposition 6.8 for the actual quiet and triggered sequences.
The signed observable, both center limits and the disk geometry refer
to the same subsequence of the one fixed hierarchy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalProposition68
open Set Filter MeasureTheory Scales Euler Compactness
open OriginalAmplificationState OriginalFiniteFamilyData
open scoped ENNReal Topology

def DiskGeometry (q L:ℝ) (b:ℕ→Fin 4→Plane) : Prop :=
  (∀n i,‖b n i-(R L n:Plane)‖≤2*d q L n) ∧
  (∀n i m j,(n,i)≠(m,j)→Disjoint (Metric.ball (b n i) (a q L n)) (Metric.ball (b m j) (a q L m))) ∧
  (∀n i m j,(n,i)≠(m,j)→volume (Metric.closedBall (b n i) (a q L n)∩Metric.closedBall (b m j) (a q L m))=0) ∧
  (∀ε:ℝ,0<ε→∃K:ℕ,∀n≥K,∀i,Metric.closedBall (b n i) (a q L n)⊆Metric.ball (0:Plane) ε) ∧
  (∀x:Plane,x≠0→∃ε:ℝ,0<ε∧∃K:ℕ,∀n≥K,∀i,Disjoint (Metric.closedBall (b n i) (a q L n)) (Metric.ball x ε)) ∧
  ¬MemLp (SignedHierarchyData.datum q L b) ⊤ volume

theorem exists_instability {q:ℝ} (hq:3≤q) (hq₀:1<q) :
    ∃L>0,∃b:ℕ→Fin 4→Plane,DiskGeometry q L b ∧ HasCompactSupport (SignedHierarchyData.datum q L b) ∧
    ∃data:Branch→ℕ→Plane→ℝ,∃e:∀κ n,LagrangianEulerEvolution q hq₀ (data κ n),
    ∃φ:Plane→ℝ,∃t₀:ℝ,∃T:ℕ→ℝ,
      FiniteInstabilityHypotheses q hq₀ data e (SignedHierarchyData.datum q L b) φ t₀ (Gamma q L 0) T :=by
  obtain ⟨s,hsq,hL,hGeom,⟨η,hNum⟩,hq₁,f,ψ,T,σ,hσ,b,hConv,hCompact,φ,t₀,hFin⟩:=
    OriginalCommonEulerLimit.exists_family hq
  subst q
  let c:=fun n=>paddedCenters (f n) (ψ n) .quiet
  have hCenters (M n:ℕ)(hn:n≤M+1)(i:Fin 4):c M n i=
      QuietHierarchyEulerParameterFamily.centers s.q s.L s.B (f M).p (⟨n,Nat.lt_succ_of_le hn⟩,i):=by
    simp only [c,paddedCenters,dif_pos hn]
  have hJ:Tendsto (fun n:ℕ=>n+1) atTop atTop:=
    tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id
  have hrn:s.rn≤1/2:=by linarith only [hGeom.radius_le,hGeom.separation_le]
  have hDisk:=CofinalOriginalDiskLimit.on_same_extraction hq hGeom.macro_pos.le hGeom.macro_le hrn
    hNum (fun n=>n+1) hJ (fun n=>(f n).p) hσ hCenters (hConv .quiet)
  exact ⟨s.L,hL,b,hDisk,hCompact,_,_,φ,t₀,_,hFin⟩

end EulerLean.Patch.OriginalProposition68
