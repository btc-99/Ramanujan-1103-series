import Ramanujan1103.Period
import Ramanujan1103.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace Ramanujan1103
open Real intervalIntegral

variable {k : ℝ}
theorem T_range (ha : 0 < k) (hb : k < 1) : 0 < T k ∧ T k < 1 := by
  unfold T
  refine ⟨div_pos (by linarith) (by positivity),?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

def angle (k x : ℝ) := (x+arcsin (k*sin x))/2
def jac (k x : ℝ) := (1 + 1/√(1-k^2*sin x^2)*(k*cos x))/2

theorem angle_deriv (ha : 0 < k) (hb : k < 1) (x : ℝ) :
    HasDerivAt (angle k) (jac k x) x := by
  have h : (k*sin x)^2 < 1 := by rw [mul_pow]; linarith [rad_pos ha hb x]
  have hd := (hasDerivAt_arcsin (show k*sin x ≠ -1 by intro e; rw [e] at h; norm_num at h)
    (show k*sin x ≠ 1 by intro e; rw [e] at h; norm_num at h)).comp x
    ((Real.hasDerivAt_sin x).const_mul k)
  change HasDerivAt (fun t => arcsin (k*sin t)) (1/√(1-(k*sin x)^2)*(k*cos x)) x at hd
  rw [mul_pow] at hd
  exact ((hasDerivAt_id' x).add hd).div_const 2

theorem angle_integrand (ha : 0 < k) (hb : k < 1) (x : ℝ) :
    integrand (kc (T k)) (angle k x) * jac k x = ((1+k)/2)*integrand k x := by
  let r := √(1-k^2*sin x^2)
  have hr : 0 < r := Real.sqrt_pos.2 (rad_pos ha hb x)
  have hsq : r^2 = 1-k^2*sin x^2 := Real.sq_sqrt (rad_pos ha hb x).le
  have hs : (k*sin x)^2 < 1 := by rw [mul_pow]; linarith [rad_pos ha hb x]
  have hpos : 0 < r+k*cos x := by
    have he : (k*cos x)^2 < r^2 := by
      nlinarith [congrArg (fun t : ℝ => k^2*t) (sin_sq_add_cos_sq x)]
    nlinarith
  have hc : 1-2*sin (angle k x)^2 = cos x*r-k*sin x^2 := by
    rw [show 1-2*sin (angle k x)^2 = cos (2*angle k x) by
      rw [Real.cos_two_mul']; linarith [sin_sq_add_cos_sq (angle k x)],show 2*angle k x = x+arcsin (k*sin x) by unfold angle; ring,
        Real.cos_add,Real.sin_arcsin (by nlinarith) (by nlinarith),Real.cos_arcsin,mul_pow]
    unfold r
    ring
  have he : 1-kc (T k)^2*sin (angle k x)^2 = ((r+k*cos x)/(1+k))^2 := by
    rw [kc_T_sq ha hb]
    field_simp
    linarith only [hsq,congrArg (fun t : ℝ => k^2*t) (sin_sq_add_cos_sq x),
      congrArg (fun t : ℝ => 2*k*t) hc]
  unfold integrand jac
  rw [he,Real.sqrt_sq (div_pos hpos (by positivity)).le]
  change 1 / ((r+k*cos x)/(1+k)) * ((1+1/r*(k*cos x))/2) = (1+k)/2*(1/r)
  field_simp


theorem landen (ha : 0 < k) (hb : k < 1) : K (kc (T k)) = (1+k)*K k := by
  have ht := T_range ha hb
  have hc := kc_range ht.1 ht.2
  have hj : Continuous (jac k) := by
    have hh : Continuous (fun x => 1/√(1-k^2*sin x^2)) := integrand_cont ha hb
    exact (continuous_const.add (hh.mul (continuous_const.mul Real.continuous_cos))).div_const _
  have e := integral_comp_mul_deriv (a := 0) (b := π) (f := angle k) (f' := jac k)
    (fun x _ => angle_deriv ha hb x) hj.continuousOn (integrand_cont hc.1 hc.2)
  rw [show angle k 0 = 0 by simp [angle],show angle k π = π/2 by simp [angle]] at e
  have h : (∫ x in (0:ℝ)..π, integrand k x) = 2*K k := by
    have hs := integral_comp_sub_left (integrand k) (a := π/2) (b := π) π
    simp only [sub_self,show π-π/2 = π/2 by ring] at hs
    have eq : (fun x => integrand k (π-x)) = integrand k := by
      funext x
      simp [integrand,sin_pi_sub]
    rw [eq] at hs
    have c := integrand_cont ha hb
    rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (π/2))
      (c.intervalIntegrable (π/2) π),hs,two_mul]
    rfl
  simp only [Function.comp_apply,angle_integrand ha hb,integral_const_mul,h] at e
  change (∫ x in (0:ℝ)..π/2, integrand (kc (T k)) x) = _
  rw [← e]
  ring

theorem landen_compl (ha : 0 < k) (hb : k < 1) : K (kc k) = 2/(1+k)*K (T k) := by
  have h := landen (T_range ha hb).1 (T_range ha hb).2
  rw [T_T ha] at h
  rw [h]
  unfold T
  field_simp
  ring

theorem period_T (ha : 0 < k) (hb : k < 1) : period (T k) = 2 / period k := by
  have ht := T_range ha hb
  have h := K_pos ht.1 ht.2
  have g := K_pos ha hb
  unfold period
  rw [landen ha hb,landen_compl ha hb]
  field_simp

theorem period_descend (k : ℝ) (ha : 0 < k) (hb : k < 1) :
    period (descend k) = 2*period k := by
  have h := kc_range ha hb
  unfold descend
  rw [period_T h.1 h.2]
  unfold period
  rw [kc_kc ha hb,div_div_eq_mul_div,mul_div_assoc]

end Ramanujan1103

