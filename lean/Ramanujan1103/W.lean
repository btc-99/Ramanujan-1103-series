import Ramanujan1103.Kernel

noncomputable section
namespace Ramanujan1103
open Real Filter Topology Set intervalIntegral

@[fun_prop] theorem alpha_cont : Continuous alpha := continuous_iff_continuousAt.mpr
  fun h => (alpha_deriv h).continuousAt
@[fun_prop] theorem zed_cont : Continuous zed := continuous_iff_continuousAt.mpr
  fun h => (zed_deriv h).continuousAt

theorem kernel_cont : Continuous kernel.uncurry := by
  unfold Function.uncurry kernel
  exact continuous_const.div (by unfold rad; fun_prop) (fun p => (rad_gt p.1 p.2).ne')

theorem kernelD_cont : Continuous kernelD.uncurry := by
  unfold Function.uncurry kernelD
  apply Continuous.div (by fun_prop) (by unfold rad; fun_prop)
  exact fun p => mul_ne_zero (by norm_num) (pow_ne_zero _ (rad_gt p.1 p.2).ne')

theorem fluxD_cont : Continuous fluxD.uncurry := by
  unfold Function.uncurry fluxD
  apply Continuous.div (by fun_prop) (by unfold rad; fun_prop)
  exact fun p => (pow_ne_zero _ (rad_gt p.1 p.2).ne')

theorem W_deriv (h : ℝ) : HasDerivAt W (Wd h) h :=
  (integral_deriv kernel_cont kernelD_cont kernel_deriv h).div_const π

theorem W_pos (h : ℝ) : 0 < W h := by
  have hc : Continuous (kernel h) := kernel_cont.comp (f := fun x : ℝ => (h,x)) (continuous_const.prodMk continuous_id)
  have hp (x : ℝ) : 0 < kernel h x := one_div_pos.mpr (rad_gt h x)
  apply div_pos _ pi_pos
  have he := integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
    (continuousOn_const (c := (0:ℝ))) hc.continuousOn (fun x _ => (hp x).le)
    ⟨0,left_mem_Icc.mpr pi_pos.le,hp 0⟩
  simpa using he

theorem W_ode (h : ℝ) : HasDerivAt Wd (3/16*zed h*W h) h := by
  have hf : Continuous (fluxD h) := fluxD_cont.comp (f := fun x : ℝ => (h,x)) (continuous_const.prodMk continuous_id)
  have hk : Continuous (kernel h) := kernel_cont.comp (f := fun x : ℝ => (h,x)) (continuous_const.prodMk continuous_id)
  have hc : Continuous kernelDD.uncurry :=
    ((continuous_const.mul (zed_cont.comp continuous_fst)).mul kernel_cont).add fluxD_cont
  have he : (∫ x in (0:ℝ)..π, fluxD h x) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => flux_deriv h x) (hf.intervalIntegrable _ _)]
    simp [flux]
  have hd := (integral_deriv kernelD_cont hc kernelD_deriv h).div_const π
  unfold kernelDD at hd
  rw [integral_add ((continuous_const.mul hk).intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    he,add_zero,integral_const_mul,mul_div_assoc] at hd
  exact hd

theorem alpha_height {k : ℝ} (ha : 0 < k) (hb : k < 1) : alpha (height k) = 2*k/(1+k^2) := by
  apply (pow_left_inj₀ (alpha_range _).1.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [alpha_sq,exp_height ha hb]
  field_simp
  ring

theorem W_height {k : ℝ} (ha : 0 < k) (hb : k < 1) :
    W (height k) = √(1+k^2)*(2*K k)/π := by
  have he (x : ℝ) : kernel (height k) (π-2*x) =
      √(1+k^2)/(1+k)*integrand (kc (T k)) x := by
    have ht := T_range ha hb
    have hc := kc_range ht.1 ht.2
    have hp := rad_pos hc.1 hc.2 x
    have e : 1-alpha (height k)*cos (π-2*x) =
        (1+k)^2/(1+k^2)*(1-kc (T k)^2*sin x^2) := by
      rw [alpha_height ha hb,cos_pi_sub,Real.cos_two_mul',kc_T_sq ha hb]
      field_simp
      linarith only [congrArg (fun t : ℝ => 2*k*t) (sin_sq_add_cos_sq x)]
    unfold kernel rad integrand
    rw [e,Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    field_simp
  have hi := integral_comp_sub_mul (kernel (height k)) (a := 0) (b := π/2)
    (by norm_num : (2:ℝ) ≠ 0) π
  simp only [he,integral_const_mul,show π-2*(π/2) = 0 by ring,mul_zero,sub_zero,smul_eq_mul] at hi
  change √(1+k^2)/(1+k)*K (kc (T k)) = _ at hi
  rw [landen ha hb,show √(1+k^2)/(1+k)*((1+k)*K k) = √(1+k^2)*K k by field_simp] at hi
  unfold W
  congr 1
  linarith

end Ramanujan1103


