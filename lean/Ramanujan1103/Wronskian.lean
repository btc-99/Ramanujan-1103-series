import Ramanujan1103.W
import Ramanujan1103.TwoPoint

noncomputable section
namespace Ramanujan1103
open Real Filter Topology Set

def R (h : ℝ) := √2 * W (-h) / W h
def wr (h : ℝ) := (-√2 * Wd (-h))*W h - (√2 * W (-h))*Wd h

theorem R_height {k : ℝ} (ha : 0 < k) (hb : k < 1) :
    R (height k) = period k := by
  have ht := T_range ha hb
  have he : √2 * √(1+T k^2) = 2/(1+k)*√(1+k^2) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),mul_pow,
      Real.sq_sqrt (by positivity)]
    unfold T
    field_simp
    ring
  unfold R period
  rw [← height_T ha hb,W_height ht.1 ht.2,W_height ha hb,landen_compl ha hb,
    ← mul_div_assoc,← mul_assoc,he]
  have hp := K_pos ha hb
  have hπ := Real.pi_pos
  field_simp

theorem R_H {s : ℝ} (hs : 0 < s) : R (H s) = s := by
  obtain ⟨⟨ha,hb⟩,he⟩ := modulus_spec hs
  exact (R_height ha hb).trans he

theorem wr_deriv (h : ℝ) : HasDerivAt wr 0 h := by
  have a := ((W_ode (-h)).comp h (hasDerivAt_id' h).neg).const_mul (-√2)
  have b := ((W_deriv (-h)).comp h (hasDerivAt_id' h).neg).const_mul (√2)
  convert (a.mul (W_deriv h)).sub (b.mul (W_ode h)) using 1
  simp only [Function.comp_apply,zed_neg]
  ring

theorem R_deriv_raw (h : ℝ) : HasDerivAt R (wr 0/W h^2) h := by
  have e := is_const_of_deriv_eq_zero (f := wr) (fun x => (wr_deriv x).differentiableAt)
    (fun x => (wr_deriv x).deriv) 0 h
  rw [e]
  convert ((((W_deriv (-h)).comp h (hasDerivAt_id' h).neg).const_mul (√2)).div
    (W_deriv h) (W_pos h).ne') using 1
  simp only [Function.comp_apply,wr]
  ring

def modH (h : ℝ) := √(exp h^2+1)-exp h

theorem modH_spec (h : ℝ) :
    0 < modH h ∧ modH h < 1 ∧ height (modH h) = h := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ exp h^2+1)
  have hp := exp_pos h
  have hs := Real.sqrt_nonneg (exp h^2+1)
  have ha : 0 < modH h := by unfold modH; nlinarith
  have hb : modH h < 1 := by unfold modH; nlinarith
  refine ⟨ha,hb,Real.exp_injective ?_⟩
  rw [exp_height ha hb,div_eq_iff (by positivity)]
  unfold modH
  linarith only [he]

theorem modH_zero : Tendsto modH atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atTop.inv_tendsto_atTop
  refine squeeze_zero (fun x => (modH_spec x).1.le) (fun x => ?_) h
  change modH x ≤ (exp x)⁻¹
  rw [← one_div,le_div_iff₀ (exp_pos x)]
  obtain ⟨ha,hb,he⟩ := modH_spec x
  have ht := exp_height ha hb
  rw [he,eq_div_iff (by positivity)] at ht
  nlinarith

theorem W_one : Tendsto W atTop (𝓝 1) := by
  have h : Tendsto (fun x => K (modH x)) atTop (𝓝 (π/2)) := by
    have ht := (tendsto_const_nhds (x := π/2)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub modH_zero) (by norm_num)
    norm_num at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun x => (K_bounds (modH_spec x).1 (modH_spec x).2.1).1) (fun x => ?_)
    exact (le_div_iff₀ (sub_pos.mpr (modH_spec x).2.1)).mpr
      (by rw [mul_comm]; exact (K_bounds (modH_spec x).1 (modH_spec x).2.1).2)
  have he := ((((tendsto_const_nhds (x := (1:ℝ))).add (modH_zero.pow 2)).sqrt).mul
    (h.const_mul 2)).div (tendsto_const_nhds (x := π)) pi_ne_zero
  rw [show √(1+(0:ℝ)^2)*(2*(π/2))/π = 1 by norm_num; field_simp [pi_ne_zero]] at he
  refine he.congr' (Eventually.of_forall fun x => ?_)
  obtain ⟨ha,hb,hc⟩ := modH_spec x
  exact (W_height ha hb).symm.trans (congrArg W hc)

theorem R_growth : Tendsto (fun x => R x/x) atTop (𝓝 (2/π)) := by
  have ht : Tendsto (fun x => log (8/(1-modH x^2))) atTop (𝓝 (log 8)) := by
    have h := ((tendsto_const_nhds (x := (8:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub (modH_zero.pow 2)) (by norm_num)).log (by norm_num)
    simpa using h
  have hb : Tendsto (fun x => (π/2*R x-log (4/modH x))/x) atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := 8+π)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun x => abs_nonneg _) ?_ hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    obtain ⟨ha,hb,hc⟩ := modH_spec x
    have he := period_error_bound ha hb
    rw [← R_height ha hb,hc] at he
    rw [abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right he hx.le
  have hl := (hb.add (ht.div_atTop tendsto_id)).add (tendsto_const_nhds (x := (1:ℝ)))
  have he := hl.const_mul (2/π)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  obtain ⟨ha,hb',hc⟩ := modH_spec x
  have hm : log (8/(1-modH x^2)) = log (4/modH x)-x := by
    have hp : 0 < 1-modH x^2 := by nlinarith
    have ht := exp_height ha hb'
    rw [hc] at ht
    conv_rhs => rhs; rw [← Real.log_exp x]
    rw [← Real.log_div (by positivity) (exp_pos x).ne',ht]
    congr 1
    field_simp
    norm_num
  rw [hm]
  field_simp [pi_ne_zero]
  ring

theorem wr_value : wr 0 = 2/π := by
  let d := fun h => wr 0 / W h^2
  have hd : Tendsto d atTop (𝓝 (wr 0)) := by
    simpa [d] using (tendsto_const_nhds (x := wr 0)).div (W_one.pow 2) (by norm_num)
  have h (x : ℝ) : ∃ c, x ≤ c ∧ (0 < x → d c = (R (2*x)-R x)/x) := by
    by_cases hx : 0 < x
    · have hc : Continuous R := continuous_iff_continuousAt.mpr fun t => (R_deriv_raw t).continuousAt
      obtain ⟨c,he,ht⟩ := exists_hasDerivAt_eq_slope R d (show x < 2*x by linarith)
        hc.continuousOn (fun t _ => R_deriv_raw t)
      rw [show 2*x-x=x by ring] at ht
      exact ⟨c,he.1.le,fun _ => ht⟩
    · exact ⟨x,le_rfl,fun he => (hx he).elim⟩
  choose c hc he using h
  have ht : Tendsto c atTop atTop := tendsto_atTop_mono hc tendsto_id
  have hu : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_atTop_mono' atTop (show ∀ᶠ x : ℝ in atTop, id x ≤ 2*x from
      (eventually_ge_atTop (0:ℝ)).mono fun x hx => by dsimp; linarith) tendsto_id
  have hv := ((R_growth.comp hu).const_mul 2).sub R_growth
  rw [show 2*(2/π)-2/π = 2/π by ring] at hv
  apply tendsto_nhds_unique (hd.comp ht)
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,he x hx]
  field_simp


theorem R_deriv (h : ℝ) : HasDerivAt R (2/π/W h^2) h := by
  rw [← wr_value]
  exact R_deriv_raw h

end Ramanujan1103


