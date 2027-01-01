import Ramanujan1103.Landen

noncomputable section
namespace Ramanujan1103
open Real intervalIntegral Set

def primitive (k x : ℝ) := -log (k*cos x + √(1-k^2*sin x^2))
def model (k x : ℝ) := k*sin x / √(1-k^2*sin x^2)

variable {k x : ℝ}

theorem primitive_deriv (ha : 0 < k) (hb : k < 1) (x : ℝ) :
    HasDerivAt (primitive k) (model k x) x := by
  have h := rad_pos ha hb x
  have hr := Real.sqrt_pos.2 h
  have he : 0 < k*cos x + √(1-k^2*sin x^2) := by
    have e : (k*cos x)^2 < (√(1-k^2*sin x^2))^2 := by
      rw [Real.sq_sqrt h.le]
      nlinarith [congrArg (fun t : ℝ => k^2*t) (sin_sq_add_cos_sq x)]
    nlinarith
  have hd := (((Real.hasDerivAt_cos x).const_mul k).add
    (((((Real.hasDerivAt_sin x).pow 2).const_mul (k^2)).const_sub 1).sqrt h.ne'))
  have hh := (hd.log he.ne').neg
  convert hh using 1
  unfold model
  dsimp
  field_simp
  ring

theorem model_integral (ha : 0 < k) (hb : k < 1) :
    (∫ x in (0:ℝ)..π/2, model k x) = log (1+k) - log (kc k) := by
  have hc : Continuous (model k) := by
    unfold model
    exact (continuous_const.mul Real.continuous_sin).div (by fun_prop)
      (fun x => (Real.sqrt_pos.mpr (rad_pos ha hb x)).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv ha hb x)
    (hc.intervalIntegrable _ _)]
  simp [primitive,kc,add_comm]
  ring

theorem K_compare (ha : 0 < k) (hb : k < 1) :
    log (1+k)-log (kc k) ≤ K k ∧ K k ≤ log (1+k)-log (kc k)+π/2 := by
  have hc : Continuous (model k) := by
    unfold model
    exact (continuous_const.mul Real.continuous_sin).div (by fun_prop)
      (fun x => (Real.sqrt_pos.mpr (rad_pos ha hb x)).ne')
  have hi := hc.intervalIntegrable (0:ℝ) (π/2) (μ := MeasureTheory.volume)
  have hj := (integrand_cont ha hb).intervalIntegrable (0:ℝ) (π/2) (μ := MeasureTheory.volume)
  have ht (x : ℝ) : k*sin x ≤ 1 :=
    (mul_le_of_le_one_right ha.le (sin_le_one x)).trans hb.le
  rw [← model_integral ha hb]
  constructor
  · apply integral_mono_on pi_div_two_pos.le hi hj
    exact fun x _ => div_le_div_of_nonneg_right (ht x) (Real.sqrt_nonneg _)
  · have he : (∫ x in (0:ℝ)..π/2, integrand k x) ≤ ∫ x in (0:ℝ)..π/2, model k x + 1 := by
      apply integral_mono_on pi_div_two_pos.le hj (hi.add intervalIntegral.intervalIntegrable_const)
      intro x hx
      have hp := rad_pos ha hb x
      have hs := Real.sqrt_pos.2 hp
      have hm := mul_nonneg ha.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]))
      have hu : 1-k*sin x ≤ √(1-k^2*sin x^2) := by
        nlinarith [Real.sq_sqrt hp.le,mul_nonneg hm (sub_nonneg.mpr (ht x))]
      unfold integrand model
      rw [add_comm _ (1:ℝ),← sub_le_iff_le_add,← sub_div,div_le_iff₀ hs]
      linarith
    rw [integral_add hi intervalIntegral.intervalIntegrable_const,integral_const] at he
    simpa [K,integrand] using he

theorem K_bounds (ha : 0 < k) (hb : k < 1) :
    π/2 ≤ K k ∧ (1-k)*K k ≤ π/2 := by
  have hi := (integrand_cont ha hb).intervalIntegrable (0:ℝ) (π/2) (μ := MeasureTheory.volume)
  have ho : (∫ _ in (0:ℝ)..π/2, (1:ℝ)) = π/2 := by simp
  change π/2 ≤ (∫ x in (0:ℝ)..π/2, integrand k x) ∧
    (1-k)*(∫ x in (0:ℝ)..π/2, integrand k x) ≤ π/2
  constructor
  · apply le_trans ho.ge
    apply integral_mono_on pi_div_two_pos.le intervalIntegral.intervalIntegrable_const hi
    intro x _
    unfold integrand
    rw [le_div_iff₀ (Real.sqrt_pos.2 (rad_pos ha hb x))]
    nlinarith [Real.sq_sqrt (rad_pos ha hb x).le,mul_nonneg (sq_nonneg k) (sq_nonneg (sin x))]
  · rw [← integral_const_mul]
    apply le_trans _ ho.le
    apply integral_mono_on pi_div_two_pos.le (hi.const_mul _) intervalIntegral.intervalIntegrable_const
    intro x _
    unfold integrand
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.2 (rad_pos ha hb x))]
    have ht : sin x^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x]
    nlinarith [Real.sqrt_pos.2 (rad_pos ha hb x),Real.sq_sqrt (rad_pos ha hb x).le,
      mul_le_of_le_one_right (sq_nonneg k) ht]

theorem period_error_bound (ha : 0 < k) (hb : k < 1) :
    |π/2 * period k - log (4/k)| ≤ 8+π := by
  have hc := kc_range ha hb
  have hh := K_compare hc.1 hc.2
  rw [kc_kc ha hb] at hh
  have h := K_bounds ha hb
  have hr := div_pos (K_pos hc.1 hc.2) (K_pos ha hb)
  have he : K k * period k = K (kc k) := mul_div_cancel₀ _ (K_pos ha hb).ne'
  have hr' : 0 < period k := hr
  have hu : π/2*period k ≤ K (kc k) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right h.1 hr'.le
  have hl : (1-k)*K (kc k) ≤ π/2*period k := by
    rw [← he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.2 hr'.le
  have hn := Real.log_nonneg (show 1 ≤ 1+kc k by linarith [hc.1])
  have ht := Real.log_le_sub_one_of_pos (show 0 < 1+kc k by linarith [hc.1])
  have hg : -k*log k ≤ 1-k := by
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [Real.log_inv] at e
    have g := mul_le_mul_of_nonneg_left e ha.le
    rw [mul_sub,mul_inv_cancel₀ ha.ne'] at g
    linarith
  rw [Real.log_div (by norm_num) ha.ne',abs_le]
  constructor
  · nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),pi_pos,
      mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hb.le),
      mul_nonneg (sub_nonneg.mpr hb.le) hn]
  · linarith [hh.2,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4),pi_pos,hc.2]

end Ramanujan1103

