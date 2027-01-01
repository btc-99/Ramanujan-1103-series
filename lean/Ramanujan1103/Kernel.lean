import Ramanujan1103.Height
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace Ramanujan1103
open Real Filter Topology Set MeasureTheory

def alpha (h : ℝ) := 1/√(1+exp h^2)
def zed (h : ℝ) := 4*alpha h^2*(1-alpha h^2)
def vel (h : ℝ) := 1-2*alpha h^2

theorem alpha_range (h : ℝ) : 0 < alpha h ∧ alpha h < 1 := by
  unfold alpha
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+exp h^2),
    Real.sqrt_nonneg (1+exp h^2),sq_pos_of_pos (exp_pos h)]

theorem alpha_deriv (h : ℝ) :
    HasDerivAt alpha (-alpha h*(1-alpha h^2)) h := by
  have he := ((((Real.hasDerivAt_exp h).pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply]; positivity)).inv
    (by simp only [Pi.pow_apply]; positivity)
  simp only [alpha,one_div]
  convert he using 1
  · funext t
    simp [alpha]
  · norm_num [Pi.pow_apply]
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+exp h^2)]

theorem zed_deriv (h : ℝ) : HasDerivAt zed (-2*zed h*vel h) h := by
  have h1 := (alpha_deriv h).pow 2
  convert (h1.const_mul 4).mul (h1.const_sub 1) using 1
  unfold zed vel
  simp only [Pi.pow_apply]
  ring

theorem vel_deriv (h : ℝ) : HasDerivAt vel (zed h) h := by
  convert (((alpha_deriv h).pow 2).const_mul 2).const_sub 1 using 1
  unfold zed
  ring

theorem vel_sq (h : ℝ) : vel h^2 = 1-zed h := by unfold vel zed; ring

theorem alpha_sq (h : ℝ) : alpha h^2 = 1/(1+exp h^2) := by
  unfold alpha
  rw [div_pow,Real.sq_sqrt (by positivity),one_pow]

theorem alpha_neg (h : ℝ) : alpha (-h)^2 = 1-alpha h^2 := by
  rw [alpha_sq,alpha_sq,exp_neg]
  field_simp
  ring

theorem zed_neg (h : ℝ) : zed (-h) = zed h := by
  unfold zed
  rw [alpha_neg]
  ring

theorem zed_cosh (h : ℝ) : zed h = 1/cosh h^2 := by
  unfold zed
  rw [alpha_sq,Real.cosh_eq,exp_neg]
  field_simp
  ring

theorem vel_pos {h : ℝ} (hh : 0 < h) : 0 < vel h := by
  unfold vel
  rw [alpha_sq]
  field_simp
  nlinarith [Real.one_lt_exp_iff.mpr hh]

theorem zed_range {h : ℝ} (hh : 0 < h) : 0 < zed h ∧ zed h < 1 := by
  constructor
  · rw [zed_cosh]
    exact one_div_pos.mpr (sq_pos_of_pos (cosh_pos _))
  · linarith [vel_sq h,sq_pos_of_pos (vel_pos hh)]

/-- Differentiation on a fixed compact interval. -/
theorem integral_deriv {f g : ℝ → ℝ → ℝ}
    (hc : Continuous f.uncurry) (hd : Continuous g.uncurry)
    (he : ∀ h x, HasDerivAt (fun t => f t x) (g h x) h) (h : ℝ) :
    HasDerivAt (fun t => ∫ x in (0:ℝ)..π, f t x) (∫ x in (0:ℝ)..π, g h x) h := by
  have hf (t : ℝ) : Continuous (f t) := hc.comp (continuous_const.prodMk continuous_id)
  have hg (t : ℝ) : Continuous (g t) := hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := h-1) (b := h+1)).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := π))).exists_bound_of_continuousOn hd.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (μ := volume) (bound := fun _ => M) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    ((hf h).intervalIntegrable _ _) (hg h).aestronglyMeasurable ?_
    intervalIntegral.intervalIntegrable_const (Eventually.of_forall fun x _ t _ => he t x)).2
  refine Eventually.of_forall fun x hx t ht => hM (t,x) ⟨?_,uIoc_subset_uIcc hx⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

def rad (h x : ℝ) := √(1-alpha h*cos x)
def kernel (h x : ℝ) := 1/rad h x
def kernelD (h x : ℝ) := -alpha h*(1-alpha h^2)*cos x/(2*rad h x^3)
def flux (h x : ℝ) := alpha h*(1-alpha h^2)/2*sin x/rad h x^3
def fluxD (h x : ℝ) := alpha h*(1-alpha h^2)/4*
    (2*cos x-3*alpha h+alpha h*cos x^2)/rad h x^5
def kernelDD (h x : ℝ) := (3/16*zed h)*kernel h x + fluxD h x
def W (h : ℝ) := (∫ x in (0:ℝ)..π, kernel h x)/π
def Wd (h : ℝ) := (∫ x in (0:ℝ)..π, kernelD h x)/π

theorem rad_arg (h x : ℝ) : 0 < 1-alpha h*cos x :=
  sub_pos.mpr ((mul_le_of_le_one_right (alpha_range h).1.le (cos_le_one x)).trans_lt
    (alpha_range h).2)
theorem rad_gt (h x : ℝ) : 0 < rad h x := Real.sqrt_pos.mpr (rad_arg h x)
theorem rad_sq (h x : ℝ) : rad h x ^ 2 = 1-alpha h*cos x := Real.sq_sqrt (rad_arg h x).le

theorem rad_h (h x : ℝ) : HasDerivAt (fun t => rad t x)
    (alpha h*(1-alpha h^2)*cos x/(2*rad h x)) h := by
  convert (((alpha_deriv h).mul_const (cos x)).const_sub 1).sqrt (rad_arg h x).ne' using 1
  unfold rad
  ring

theorem kernel_deriv (h x : ℝ) : HasDerivAt (fun t => kernel t x) (kernelD h x) h := by
  have hp := rad_gt h x
  convert (hasDerivAt_const h (1:ℝ)).div (rad_h h x) hp.ne' using 1
  unfold kernelD
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem kernelD_deriv (h x : ℝ) : HasDerivAt (fun t => kernelD t x) (kernelDD h x) h := by
  have hp := rad_gt h x
  have a := alpha_deriv h
  convert (((a.neg.mul ((a.pow 2).const_sub 1)).mul_const (cos x)).div
    (((rad_h h x).pow 3).const_mul 2) (by simp only [Pi.pow_apply]; positivity)) using 1
  unfold kernelDD kernel zed fluxD
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp
  ring_nf
  simp only [show rad h x^6 = (1-alpha h*cos x)^3 by rw [← rad_sq]; ring,show rad h x^4 = (1-alpha h*cos x)^2 by rw [← rad_sq]; ring,rad_sq]
  ring

theorem flux_deriv (h x : ℝ) : HasDerivAt (flux h) (fluxD h x) x := by
  have hp := rad_gt h x
  have hr : HasDerivAt (rad h) (alpha h*sin x/(2*rad h x)) x := by
    convert (((Real.hasDerivAt_cos x).const_mul (alpha h)).const_sub 1).sqrt
      (rad_arg h x).ne' using 1
    unfold rad
    ring
  convert ((Real.hasDerivAt_sin x).const_mul (alpha h*(1-alpha h^2)/2)).div
    (hr.pow 3) (by simp only [Pi.pow_apply]; positivity) using 1
  unfold fluxD
  simp only [Pi.pow_apply]
  field_simp
  ring_nf
  simp only [show rad h x^4 = (1-alpha h*cos x)^2 by rw [← rad_sq]; ring,rad_sq,show sin x^2 = 1-cos x^2 by linarith [sin_sq_add_cos_sq x]]
  ring

end Ramanujan1103




