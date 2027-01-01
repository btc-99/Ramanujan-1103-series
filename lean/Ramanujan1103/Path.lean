import Ramanujan1103.Inverse

noncomputable section
namespace Ramanujan1103
open Filter Topology Real

def leftMod (s : ℝ) := modulus (s/29)
def pathX (s : ℝ) := X (leftMod s) (modulus s)
def pathY (s : ℝ) := Y (leftMod s) (modulus s)
def pathU (s : ℝ) := U (leftMod s) (modulus s)
def pathP (s : ℝ) := product (pathX s) (pathY s) (pathU s)

variable {s : ℝ}
theorem path_pair (hs : 0 < s) : OrderedPair (leftMod s) (modulus s) := by
  have a := modulus_spec (show 0 < s/29 by positivity)
  have b := modulus_spec hs
  refine ⟨b.1.1,(period_order a.1 b.1).mp ?_,a.1.2⟩
  rw [a.2,b.2]
  linarith

theorem path_curve (hs : 0 < s) : Curve (pathX s) (pathY s) := by
  have p := path_pair hs
  apply (curve_iff p.xpos p.ypos).mpr
  apply (modular_29 p.pos p.lt p.top).mp
  change period (modulus s) = 29 * period (modulus (s/29))
  rw [(modulus_spec hs).2,(modulus_spec (show 0 < s/29 by positivity)).2]
  ring

theorem path_reflect (hs : 0 < s) : T (leftMod s) = modulus (58/s) := by
  have p := path_pair hs
  have hk := p.pos.trans p.lt
  apply period_inj (T_range hk p.top) (modulus_spec (by positivity)).1
  rw [period_T hk p.top,(modulus_spec (show 0 < 58/s by positivity)).2]
  unfold leftMod
  rw [(modulus_spec (show 0 < s/29 by positivity)).2]
  ring

theorem path_cont (hs : 0 < s) :
    ContinuousAt pathX s ∧ ContinuousAt pathY s ∧ ContinuousAt pathU s := by
  have p := path_pair hs
  have a : ContinuousAt leftMod s :=
    (modulus_cont (show 0 < s/29 by positivity)).comp (f := fun x : ℝ => x/29) (continuousAt_id.div_const (29:ℝ))
  have b := modulus_cont hs
  have ct : ContinuousAt (fun t => geom (leftMod t) (modulus t)) s := by
    unfold geom
    fun_prop
  have cb : ContinuousAt (fun t => bprod (leftMod t) (modulus t)) s := by
    unfold bprod kc
    fun_prop
  have cu : ContinuousAt pathU s := by
    unfold pathU U
    exact (cb.div (continuousAt_const.mul ct) (mul_pos (by norm_num) p.tpos).ne').rpow_const
      (Or.inr (by norm_num))
  have cg : ContinuousAt (fun t => gap (leftMod t) (modulus t)) s := by
    unfold gap
    fun_prop
  have cd : ContinuousAt (fun t => delta (leftMod t) (modulus t)) s := by
    unfold delta
    fun_prop
  have ht : 0 < geom (leftMod s) (modulus s) := p.tpos
  have hu : 0 < pathU s := p.upos
  refine ⟨?_,?_,cu⟩
  · exact (cg.div ((continuousAt_const.mul ct).mul cu)
      (mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') hu.ne')).sqrt
  · exact (cd.div ((continuousAt_const.mul ct).mul (cu.pow 2))
      (mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') (pow_ne_zero _ hu.ne'))).sqrt

theorem path_diagonal (hs : 0 < s) : pathX s = pathY s ↔ s = √58 := by
  have p := path_pair hs
  have hk := p.pos.trans p.lt
  constructor
  · intro e
    have h := path_curve hs
    have q : Quartic (pathX s) (pathY s) (pathU s) := p.quartic
    rw [← e] at h q
    have hu : U (leftMod s) (modulus s) = 1 := (center p.xpos p.upos h q).2.1
    have ht := p.beq
    rw [hu] at ht
    have hg := p.geq
    have hd := p.deq
    unfold pathX pathY at e
    rw [hu,e] at hg
    rw [hu] at hd
    unfold gap at hg
    unfold delta at hd
    have he : T (leftMod s) = modulus s := by
      unfold T
      rw [div_eq_iff (by positivity)]
      linarith only [hg,hd,ht]
    rw [path_reflect hs] at he
    have hr := congrArg period he
    rw [(modulus_spec hs).2,(modulus_spec (show 0 < 58/s by positivity)).2,div_eq_iff hs.ne'] at hr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 58),Real.sqrt_nonneg 58]
  · intro e
    have ht : T (leftMod s) = modulus s := by
      rw [path_reflect hs,show 58/s = s by
        rw [div_eq_iff hs.ne',← sq,e,Real.sq_sqrt (by norm_num)]]
    have he := p.xref
    rw [show T (modulus s) = leftMod s by rw [← ht,T_T hk],ht] at he
    exact he

theorem path_center :
    pathX √58 = 7 ∧ pathY √58 = 7 ∧ pathU √58 = 1 ∧ pathP √58 = 9801 := by
  have hs : 0 < √58 := by positivity
  have p := path_pair hs
  have h := path_curve hs
  have q : Quartic (pathX √58) (pathY √58) (pathU √58) := p.quartic
  have e := (path_diagonal hs).mpr rfl
  rw [← e] at h q
  obtain ⟨hx,hu,hp⟩ := center p.xpos p.upos h q
  unfold pathP
  rw [← e]
  exact ⟨hx,hx,hu,hp⟩

theorem path_limit :
    Tendsto (fun s => (pathP s - 9801)/(pathU s^3-1)^2) (𝓝[≠] (√58))
      (𝓝 (3640*1103/9801)) := by
  have hs : 0 < √58 := by positivity
  obtain ⟨tx,ty,tu⟩ := path_cont hs
  obtain ⟨hx,hy,hu,_⟩ := path_center
  unfold ContinuousAt at tx ty tu
  rw [hx] at tx
  rw [hy] at ty
  rw [hu] at tu
  have hp : ∀ᶠ s in 𝓝[≠] (√58), pathX s ≠ pathY s ∧ Curve (pathX s) (pathY s) ∧
      Quartic (pathX s) (pathY s) (pathU s) := by
    filter_upwards [(lt_mem_nhds hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s h hn
    exact ⟨mt (path_diagonal h).mp hn,path_curve h,(path_pair h).quartic⟩
  have e := local_limit (tx.mono_left nhdsWithin_le_nhds) (ty.mono_left nhdsWithin_le_nhds)
    (tu.mono_left nhdsWithin_le_nhds) hp
  rw [show (99:ℝ)^2 = 9801 by norm_num] at e
  exact e

end Ramanujan1103


