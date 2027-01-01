import Ramanujan1103.Path

noncomputable section
namespace Ramanujan1103
open Real Filter Topology

def H (s : ℝ) := height (modulus s)
def h58 := H (√58)

theorem exp_height {k : ℝ} (ha : 0 < k) (hb : k < 1) :
    exp (height k) = (1-k^2)/(2*k) := by
  exact Real.exp_log (div_pos (by nlinarith) (by positivity))

theorem height_T {k : ℝ} (ha : 0 < k) (hb : k < 1) : height (T k) = -height k := by
  apply Real.exp_injective
  have h := T_range ha hb
  rw [exp_height h.1 h.2,exp_neg,exp_height ha hb]
  have he : 0 < 1-k^2 := by nlinarith
  have hf : 0 < 1-k := by linarith
  unfold T
  field_simp
  ring

theorem H_cont {s : ℝ} (hs : 0 < s) : ContinuousAt H s := by
  obtain ⟨⟨ha,hb⟩,_⟩ := modulus_spec hs
  have hm := modulus_cont hs
  have hp : 0 < 1-modulus s^2 := by nlinarith
  unfold H height
  exact ((continuousAt_const.sub (hm.pow 2)).div (continuousAt_const.mul hm)
    (by positivity)).log (div_pos hp (by positivity)).ne'

theorem OrderedPair.exp_sum {k l : ℝ} (p : OrderedPair k l) :
    exp ((height l+height k)/2) = U k l^3 := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.tpos
  apply (pow_left_inj₀ (exp_pos _).le (pow_pos p.upos _).le (by decide : (2:ℕ) ≠ 0)).mp
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*((height l+height k)/2) = height l+height k by
    push_cast; ring,exp_add,exp_height hl (p.lt.trans p.top),exp_height hk p.top,p.cube,div_pow]
  unfold bprod
  rw [mul_pow,mul_pow,kc_sq hk p.top,kc_sq hl (p.lt.trans p.top),p.tsq]
  field_simp


theorem OrderedPair.cosh_diff {k l : ℝ} (p : OrderedPair k l) :
    cosh ((height l-height k)/2) = product (X k l) (Y k l) (U k l) := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.tpos
  have hb := p.bpos
  have he : exp ((height l-height k)/2) =
      exp (height l) / exp ((height l+height k)/2) := by
    rw [← exp_sub]
    congr 1
    ring
  have hf : exp (-((height l-height k)/2)) =
      exp (height k) / exp ((height l+height k)/2) := by
    rw [← exp_sub]
    congr 1
    ring
  rw [Real.cosh_eq,he,hf,p.exp_sum,p.cube,exp_height hl (p.lt.trans p.top),
    exp_height hk p.top,p.factors]
  field_simp
  linarith only [congrArg (fun t : ℝ => (1-k*l)*(k+l)*t) p.tsq]

theorem path_uv {s : ℝ} (hs : 0 < s) :
    pathP s = cosh ((H s + H (58/s))/2) ∧
    pathU s^3 = exp ((H s - H (58/s))/2) := by
  have p := path_pair hs
  have he : H (58/s) = -height (leftMod s) := by
    unfold H
    rw [← path_reflect hs,height_T (p.pos.trans p.lt) p.top]
  rw [he,sub_neg_eq_add,← sub_eq_add_neg]
  exact ⟨p.cosh_diff.symm,p.exp_sum.symm⟩

theorem center_cosh : cosh h58 = 9801 := by
  have h := (path_uv (show 0 < √58 by positivity)).1
  rw [path_center.2.2.2,show 58/√58 = √58 by
    rw [div_eq_iff (by positivity),← sq,Real.sq_sqrt (by norm_num)],add_self_div_two] at h
  exact h.symm

theorem center_positive : 0 < h58 := by
  have p := path_pair (show 0 < √58 by positivity)
  have ht := path_reflect (show 0 < √58 by positivity)
  rw [show 58/√58 = √58 by rw [div_eq_iff (by positivity),← sq,Real.sq_sqrt (by norm_num)]] at ht
  have hk := p.pos.trans p.lt
  have hg : T (modulus √58) = leftMod √58 := by rw [← ht,T_T hk]
  have h := p.lt
  rw [← hg] at h
  unfold T at h
  rw [lt_div_iff₀ (add_pos (by norm_num) p.pos)] at h
  unfold h58 H height
  apply Real.log_pos
  rw [lt_div_iff₀ (mul_pos (by norm_num) p.pos)]
  linarith

theorem center_sinh : sinh h58 = √(9801^2-1) := by
  rw [← center_cosh,← Real.sinh_sq,Real.sqrt_sq (Real.sinh_pos_iff.mpr center_positive).le]

theorem symmetric_limit :
    Tendsto (fun s => (cosh ((H s+H (58/s))/2) - cosh h58) /
      (exp ((H s-H (58/s))/2)-1)^2) (𝓝[≠] (√58)) (𝓝 (3640*1103/9801)) := by
  refine path_limit.congr' ?_
  filter_upwards [(lt_mem_nhds (by positivity : 0 < √58)).filter_mono nhdsWithin_le_nhds]
    with s hs
  rw [(path_uv hs).1,(path_uv hs).2,center_cosh]

end Ramanujan1103
