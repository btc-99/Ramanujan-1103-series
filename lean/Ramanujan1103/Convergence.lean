import Ramanujan1103.Series

noncomputable section
namespace Ramanujan1103

/-- The four new factorial factors are each at most 4(n+1). -/
theorem factorial_bound (n : ℕ) :
    (4*n).factorial ≤ 256^n * n.factorial^4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ 256]
    calc
      _ ≤ 4*(n+1)*(4*(n+1)*(4*(n+1)*(4*(n+1)*(256^n*n.factorial^4)))) := by
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ih)))
      _ = _ := by ring

theorem linear_bound (n : ℕ) : 1103+26390*n ≤ 26390*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ]
    omega

/-- Absolute convergence of the positive series before multiplication by the prefactor.
This theorem needs neither a modular equation nor a special value of K. -/
theorem summable_terms :
    Summable (fun n : ℕ => coeff n * ((1103+26390*(n:ℝ))/(396:ℝ)^(4*n))) := by
  have hg := summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 512/396^4 by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hg.mul_left (26390:ℝ))
  · unfold coeff
    positivity
  · have hf : (Nat.factorial (4*n) : ℝ) ≤ (256:ℝ)^n * (n.factorial : ℝ)^4 := by
      exact_mod_cast factorial_bound n
    have hl : 1103+26390*(n:ℝ) ≤ 26390*(2:ℝ)^n := by
      exact_mod_cast linear_bound n
    have hc : coeff n ≤ (256:ℝ)^n := by
      unfold coeff
      exact (div_le_iff₀ (by positivity)).mpr hf
    calc
      _ ≤ (256:ℝ)^n * ((26390*2^n)/396^(4*n)) :=
        mul_le_mul hc (div_le_div_of_nonneg_right hl (by positivity))
          (by positivity) (by positivity)
      _ = 26390 * ((512:ℝ)/396^4)^n := by
        rw [pow_mul (396:ℝ) 4 n, div_pow, show (512:ℝ) = 256*2 by norm_num,
          mul_pow]
        ring

end Ramanujan1103
