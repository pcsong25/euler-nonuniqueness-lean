import EulerLean.Patch.SupportedCompactMatchingStreamC0

/-!+# ONE compact C0-time stream for every separated original receiving tube

The SAME primary time clamp is used for the full finite family. Actual
supported local radial cutoffs are constructed from the original field
and closed spatial data. Separation excludes every other support on an
OPEN neighborhood of each receiving compact tube, before the scalar,
actual spatial jets or stream fields are identified. Genuine finite
derivative identities then give the summed scalar's C0 spatial jets.

No stream, field extension, candidate, flow, time jet or norm certificate
is supplied. Pair separation/current tube geometry and closed center C0
are honest stopped-regime inputs. Cutoff curl away from the common
matching neighborhood is retained; no total auxiliary Euler/transport
assertion is made. Source PDF pp.24,78--79,86.
-/

noncomputable section
namespace EulerLean.Patch.ClusterCompactMatchingStreamC0
open Set Filter Euler
open scoped Topology

theorem exists_compact_stream {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T r R ell:ℝ} (hT:0≤T) (hr:0<r) (hRr:R<r) (hsepRadius:2*r<ell)
    {b:ι→ℝ→Plane} (hb:∀i,ContinuousOn (b i) (Icc (0:ℝ) T))
    (hsep:∀t∈Icc (0:ℝ) T,∀i j,i≠j→ell≤‖b i t-b j t‖)
    {V:ℝ×Plane→Plane}
    (hC:∀i,ContinuousOn V {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.ball (b i p.1) r})
    (hSlice:∀i t,t∈Icc (0:ℝ) T→ContDiffOn ℝ (⊤:ℕ∞) (fun x=>V (t,x)) (Metric.ball (b i t) r))
    (hG:∀i,ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>V (p.1,x)) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.ball (b i p.1) r})
    (hdiv:∀i t,t∈Icc (0:ℝ) T→∀x∈Metric.ball (b i t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y=>V (t,y)) x).toLinearMap=0) :
    ∃(Pe:ℝ×Plane→ℝ)(N:Set (ℝ×Plane))(B:Set Plane),
      Continuous Pe ∧ (∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (t,x))) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2) ∧
      HasCompactSupport Pe ∧ IsCompact B ∧ (∀t x,x∉B→Pe (t,x)=0) ∧ IsOpen N ∧
      (∀i t,t∈Icc (0:ℝ) T→∀x∈Metric.closedBall (b i t) R,(t,x)∈N) ∧
      (∀p∈N,p.1∈Icc (0:ℝ) T→∃i,p.2∈Metric.ball (b i p.1) r) ∧
      ∀p∈N,p.1∈Icc (0:ℝ) T→
        StreamTestDerivatives.streamTest Pe p=V p ∧
        fderiv ℝ (fun x=>StreamTestDerivatives.streamTest Pe (p.1,x)) p.2=
          fderiv ℝ (fun x=>V (p.1,x)) p.2 := by
  classical
  have hLocal (i:ι):=SupportedCompactMatchingStreamC0.exists_compact_stream hT hr hRr
    (hb i) (hC i) (hSlice i) (hG i) (hdiv i)
  choose P N B hP0 hPs hPD hPH hc hSupp hB hPB hN hKN hNS hMatch using hLocal
  let O (i:ι):=N i ∩ (⋃j∈Finset.univ.erase i,tsupport (P j))ᶜ
  have hO (i:ι):IsOpen (O i):=(hN i).inter
    ((Finset.univ.erase i).isCompact_biUnion (fun j _=>hc j)).isClosed.isOpen_compl
  have hKO (i:ι) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane)
      (hx:x∈Metric.closedBall (b i t) R):(t,x)∈O i:=by
    refine ⟨hKN i t ht x hx,?_⟩
    intro hother
    obtain ⟨j,hj,hpj⟩:=mem_iUnion₂.mp hother
    have hIn:=hSupp j hpj
    have he:=ClosedTimeSpatialExtension.extend_eq hT (b j) ht
    change x∈Metric.ball (ClosedTimeSpatialExtension.extend hT (b j) t) r at hIn
    rw [he] at hIn
    have hxi:‖x-b i t‖≤R:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hxj:‖x-b j t‖<r:=by simpa only [Metric.mem_ball,dist_eq_norm] using hIn
    have htriangle:‖b i t-b j t‖≤‖x-b i t‖+‖x-b j t‖:=by
      simpa only [sub_add_sub_cancel,norm_sub_rev] using norm_add_le (b i t-x) (x-b j t)
    have hGap:=hsep t ht i j (Finset.mem_erase.mp hj).1.symm
    linarith
  let Q (p:ℝ×Plane):=∑i,P i p
  have hQP (i:ι):EqOn Q (P i) (O i):=by
    intro p hp
    change (∑j,P j p)=P i p
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact image_eq_zero_of_notMem_tsupport (fun hj=>hp.2
        (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,hj⟩))
    · exact fun hi=>(hi (Finset.mem_univ i)).elim
  have hW (i:ι):EqOn (StreamTestDerivatives.streamTest Q)
      (StreamTestDerivatives.streamTest (P i)) (O i):=by
    have hD:=SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open (hO i) (hQP i)
    intro p hp
    change perp ((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (fun x=>Q (p.1,x)) p.2))=_
    have hd:fderiv ℝ (fun x=>Q (p.1,x)) p.2=fderiv ℝ (fun x=>P i (p.1,x)) p.2:=hD hp
    rw [hd]
    rfl
  have hDW (i:ι):=SpatialDerivativeProduct.fderiv_eqOn_of_eqOn_open (hO i) (hW i)
  have hDC (i:ι) (t:ℝ):Differentiable ℝ (fun x=>P i (t,x)):=
    (hPs i t).differentiable (by simp)
  have hHC (i:ι) (t:ℝ):Differentiable ℝ (fderiv ℝ (fun x=>P i (t,x))):=
    ((contDiff_infty_iff_fderiv.mp (hPs i t)).2).differentiable (by simp)
  have hDE (t:ℝ)(x:Plane):fderiv ℝ (fun y=>Q (t,y)) x=
      ∑i,fderiv ℝ (fun y=>P i (t,y)) x:=
    fderiv_fun_sum (fun i _=>(hDC i t x))
  have hHE (t:ℝ)(x:Plane):fderiv ℝ (fderiv ℝ (fun y=>Q (t,y))) x=
      ∑i,fderiv ℝ (fderiv ℝ (fun y=>P i (t,y))) x:=by
    have he:fderiv ℝ (fun y=>Q (t,y))=(fun x=>∑i,fderiv ℝ (fun y=>P i (t,y)) x):=
      funext (hDE t)
    rw [he]
    exact fderiv_fun_sum (fun i _=>hHC i t x)
  have hQC:Continuous Q:=continuous_finsetSum _ (fun i _=>hP0 i)
  have hQS:∀t:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>Q (t,x)):=
    fun t=>ContDiff.sum (fun i _=>hPs i t)
  have hQD:Continuous (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Q (p.1,x)) p.2):=
    (continuous_finsetSum _ (fun i _=>hPD i)).congr (fun p=>(hDE p.1 p.2).symm)
  have hQH:Continuous (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Q (p.1,x))) p.2):=
    (continuous_finsetSum _ (fun i _=>hPH i)).congr (fun p=>(hHE p.1 p.2).symm)
  have hQc:HasCompactSupport Q:=by
    have hsum:HasCompactSupport (∑i,P i):=HasCompactSupport.finset_sum (fun i _=>hc i)
    have he:Q=∑i,P i:=by
      funext p
      exact (Finset.sum_apply p Finset.univ P).symm
    rw [he]
    exact hsum
  refine ⟨Q,⋃i,O i,⋃i,B i,hQC,hQS,hQD,hQH,hQc,isCompact_iUnion hB,?_,isOpen_iUnion hO,
    ?_,?_,?_⟩
  · intro t x hx
    apply Finset.sum_eq_zero
    intro i _
    exact hPB i t x (fun hi=>hx (mem_iUnion.mpr ⟨i,hi⟩))
  · intro i t ht x hx
    exact mem_iUnion.mpr ⟨i,hKO i t ht x hx⟩
  · intro p hp ht
    obtain ⟨i,hpi⟩:=mem_iUnion.mp hp
    exact ⟨i,hNS i p hpi.1 ht⟩
  · intro p hp ht
    obtain ⟨i,hpi⟩:=mem_iUnion.mp hp
    have hm:=hMatch i p hpi.1 ht
    exact ⟨(hW i hpi).trans hm.1,(hDW i hpi).trans hm.2⟩

end EulerLean.Patch.ClusterCompactMatchingStreamC0
