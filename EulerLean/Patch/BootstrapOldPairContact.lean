import EulerLean.Patch.BootstrapAccidentalPatchBoundary
import EulerLean.Patch.BootstrapStageNeighborhood

/-! Strict provisional pair faces from the genuinely improved pair
outputs strictly before a contact whose own outgoing entry is earlier.
Prescribed events at other levels are allowed. The direction and the
physical entry vectors remain the very same measured ones. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOldPairContact
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapSectionRestriction BootstrapSectionLeftPersistence BootstrapStageNeighborhood
open HierarchySourceCurrentWeightedDefectC1
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference}

theorem from_prefixes {S tout Rpair CpRaw Cgrow E:ℝ} (h3:3≤q) (hC:C.positive)
    (hS:S∈Ioc (0:ℝ) 1) {n:ℕ} (hn:n≤N)
    (hEntry:tout<S)
    (hout:outgoing q L N n S C.hStar C.Rout (tags h)=some tout)
    (turn:ℕ→Circle) (hm:Matched C r h S turn)
    (before:∀H∈Ico (0:ℝ) S,Regime C B r h H ∧
      Proposition44.PairOutput C r h H Rpair CpRaw Cgrow E ∧ Proposition45Parameters.conclusion (H:=H) C h):
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] S,
      let b:=centers h 1 n
      let y:=GeneralPairs.q (b t)
      let e:=turn n*r.baseDirection
      let len:=C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
      C.c₀*len< inner ℝ y (e:Plane) ∧ ‖y‖<C.C₀*len ∧
      |inner ℝ y (perp (e:Plane))|<C.ε₀*inner ℝ y (e:Plane) ∧
      ‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖<C.ε₀*d q L n ∧
      ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖<C.ε₀*d q L n ∧
      ‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q):=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  let b:=centers h 1 n
  let y:=fun t=>GeneralPairs.q (b t)
  let e:=turn n*r.baseDirection
  let len:=fun t=>C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
  let x:=(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q)
  have hSub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have hOut:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,outgoing q L N n t C.hStar C.Rout (tags h)=some tout:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hEntry)] with t ht hto
    exact (outgoing_prefix h h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le).trans (clip_some.mpr ⟨hout,hto⟩)
  have hSelf:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,t∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  have htout:tout∈Icc (0:ℝ) S:=by
    exact (section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hS.1.le (tags h) (N-n)).2 tout
      (by simpa only [outgoing,if_pos hn] using hout)
  have hOld:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,
      2*C.c₀*len t< inner ℝ (y t) (e:Plane) ∧ ‖y t‖<(C.C₀/2)*len t ∧
      |inner ℝ (y t) (perp (e:Plane))|<(C.ε₀/2)*inner ℝ (y t) (e:Plane) ∧
      ‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖<(C.ε₀/2)*d q L n ∧
      ‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖<(C.ε₀/2)*d q L n ∧
      ‖offset q L n (tags h 1) t‖≤C.Cχ*x:=by
    filter_upwards [hSelf,hOut] with t ht hot
    obtain ⟨reg,pairs,impulse⟩:=before t ht
    have hEntry:tout≤t:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) ht.1
      (tags h) (N-n)).2 tout (by simpa only [outgoing,if_pos hn] using hot)).2
    have mt:=matched_prefix h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le hm
    have hi:=((pairs n hn tout hot turn mt).1 t ⟨hEntry,le_rfl⟩)
    refine ⟨hi.2.1.1,hi.2.1.2.1,hi.2.1.2.2,?_,?_,?_⟩
    · simpa only [GeneralPairs.d₁,GeneralPairs.d₂,b,SourceCanonicalCompanionSharp.tag,show (0:Fin 2)=0 from rfl,if_true,
        show (1:Fin 2)≠0 by decide,if_false] using hi.2.2 (0:Fin 2)
    · simpa only [GeneralPairs.d₁,GeneralPairs.d₂,b,SourceCanonicalCompanionSharp.tag,show (1:Fin 2)≠0 by decide,if_false,
        show (0:Fin 2)=0 from rfl,if_true] using hi.2.2 (1:Fin 2)
    · simpa only [x,mul_assoc] using (impulse t ⟨ht.1,le_rfl⟩).1 n hn
        (show inStage q L N n t C.hStar C.Rout (tags h) 1 .pair t from ⟨rfl,tout,hEntry,hot⟩)
  have hc:=center_continuous h h3 1 n
  have hy:ContinuousOn y (Icc (0:ℝ) 1):=
    (((hc 0).add (hc 2)).div_const (2:Plane)).sub (((hc 1).add (hc 3)).div_const (2:Plane))
  have hl:Continuous len:=by dsimp only [len];fun_prop
  have hp:ContinuousOn (fun t=>inner ℝ (y t) (e:Plane)) (Icc (0:ℝ) 1):=hy.inner continuousOn_const
  have ht:ContinuousOn (fun t=>|inner ℝ (y t) (perp (e:Plane))|) (Icc (0:ℝ) 1):=(hy.inner continuousOn_const).abs
  have hd1:ContinuousOn (fun t=>‖GeneralPairs.d₁ (b t)-GeneralPairs.d₁ (b tout)‖) (Icc (0:ℝ) 1):=
    (((hc 0).sub (hc 2)).sub continuousOn_const).norm
  have hd2:ContinuousOn (fun t=>‖GeneralPairs.d₂ (b t)-GeneralPairs.d₂ (b tout)‖) (Icc (0:ℝ) 1):=
    (((hc 1).sub (hc 3)).sub continuousOn_const).norm
  have ho:ContinuousOn (fun t=>‖offset q L n (tags h 1) t‖) (Icc (0:ℝ) 1):=
    (BootstrapFiniteSections.axes_continuous h h3 1 n).snd.norm
  have lim (f g:ℝ→ℝ) (hf:ContinuousOn f (Icc (0:ℝ) 1)) (hg:ContinuousOn g (Icc (0:ℝ) 1))
      (hle:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,f t≤g t):f S≤g S:=
    le_of_tendsto_of_tendsto ((hf S ⟨hS.1.le,hS.2⟩).mono hSub) ((hg S ⟨hS.1.le,hS.2⟩).mono hSub) hle
  have hpLe:=lim _ _ (hl.const_mul (2*C.c₀)).continuousOn hp (hOld.mono fun _ h=>h.1.le)
  have hnLe:=lim _ _ hy.norm (hl.const_mul (C.C₀/2)).continuousOn (hOld.mono fun _ h=>h.2.1.le)
  have htLe:=lim _ _ ht (hp.const_mul (C.ε₀/2)) (hOld.mono fun _ h=>h.2.2.1.le)
  have h1Le:=lim _ _ hd1 continuousOn_const (hOld.mono fun _ h=>h.2.2.2.1.le)
  have h2Le:=lim _ _ hd2 continuousOn_const (hOld.mono fun _ h=>h.2.2.2.2.1.le)
  have hoLe:=lim _ _ ho continuousOn_const (hOld.mono fun _ h=>h.2.2.2.2.2)
  obtain ⟨_,_,_,_,_,_,hK,_,_,_,_,_,_,hχ,_,_,hc0,hC0,hε⟩:=hC
  have hlen:0<len S:=add_pos_of_pos_of_nonneg (mul_pos hK (d_pos q L n))
    (mul_nonneg (div_pos (Gamma_pos q L n) (d_pos q L n)).le (sub_nonneg.mpr htout.2))
  have hpr:0< inner ℝ (y S) (e:Plane):=(mul_pos (mul_pos (by norm_num) hc0) hlen).trans_le hpLe
  have hpair: C.c₀*len S< inner ℝ (y S) (e:Plane):=by nlinarith only [hpLe,mul_pos hc0 hlen]
  have hnorm:‖y S‖<C.C₀*len S:=by nlinarith only [hnLe,mul_pos hC0 hlen]
  have htrans:|inner ℝ (y S) (perp (e:Plane))|<C.ε₀*inner ℝ (y S) (e:Plane):=by
    nlinarith only [htLe,mul_pos hε hpr]
  have h1:‖GeneralPairs.d₁ (b S)-GeneralPairs.d₁ (b tout)‖<C.ε₀*d q L n:=by
    nlinarith only [h1Le,mul_pos hε (d_pos q L n)]
  have h2:‖GeneralPairs.d₂ (b S)-GeneralPairs.d₂ (b tout)‖<C.ε₀*d q L n:=by
    nlinarith only [h2Le,mul_pos hε (d_pos q L n)]
  have hx:0<x:=by dsimp only [x];positivity [Scales.h_pos L,R_pos L n]
  have hoff:‖offset q L n (tags h 1) S‖<2*C.Cχ*x:=by nlinarith only [hoLe,mul_pos hχ hx]
  have p1:= (hl.const_mul C.c₀).continuousWithinAt.eventually_lt (hp S ⟨hS.1.le,hS.2⟩) hpair
  have p2:= (hy.norm S ⟨hS.1.le,hS.2⟩).eventually_lt (hl.const_mul C.C₀).continuousWithinAt hnorm
  have p3:= (ht S ⟨hS.1.le,hS.2⟩).eventually_lt ((hp.const_mul C.ε₀) S ⟨hS.1.le,hS.2⟩) htrans
  have p4:= (hd1 S ⟨hS.1.le,hS.2⟩).eventually_lt continuousWithinAt_const h1
  have p5:= (hd2 S ⟨hS.1.le,hS.2⟩).eventually_lt continuousWithinAt_const h2
  have p6:= (ho S ⟨hS.1.le,hS.2⟩).eventually_lt continuousWithinAt_const hoff
  simpa only [x,mul_assoc] using p1.and (p2.and (p3.and (p4.and (p5.and p6))))

end EulerLean.Patch.BootstrapOldPairContact
