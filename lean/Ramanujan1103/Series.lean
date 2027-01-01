import Ramanujan1103.Evaluation

noncomputable section
namespace Ramanujan1103
open Real

def coeff (n : ℕ) : ℝ := (Nat.factorial (4*n) : ℝ) / (Nat.factorial n : ℝ)^4

def Master (z a r : ℝ) : Prop :=
  HasSum (fun n : ℕ => coeff n * (z/256)^n *
    (a+r*Real.sqrt (1-z)*(n:ℝ))) (1/Real.pi)

def Target : Prop :=
  HasSum (fun n : ℕ => (2*Real.sqrt 2/9801) *
    ((Nat.factorial (4*n) : ℝ)/(Nat.factorial n : ℝ)^4) *
    ((1103+26390*(n:ℝ))/(396:ℝ)^(4*n))) (1/Real.pi)

theorem linear_coeff :
    Real.sqrt 58 * Real.sqrt (1-1/9801^2) = 2*Real.sqrt 2/9801*26390 := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 58)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-1/9801^2)
  have hc := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsq : (Real.sqrt 58 * Real.sqrt (1-1/9801^2))^2 =
      (2*Real.sqrt 2/9801*26390)^2 := by
    simp only [mul_pow, div_pow, ha, hb, hc]
    norm_num
  have hd := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hd
  exact hd

theorem constant_coeff :
    Real.sqrt 58 / Real.sqrt (9801^2-1) * (3640*1103/9801) =
    2*Real.sqrt 2/9801*1103 := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 58)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9801^2-1)
  have hc := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsq : (Real.sqrt 58 / Real.sqrt (9801^2-1) * (3640*1103/9801))^2 =
      (2*Real.sqrt 2/9801*1103)^2 := by
    simp only [mul_pow, div_pow, ha, hb, hc]
    norm_num
  have hd := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hd
  exact hd

/-- Conditional reduction only. The analytic hypotheses must be proved separately. -/
theorem of_master {a : ℝ}
    (hm : Master (1/9801^2) a (Real.sqrt 58))
    (ha : a = Real.sqrt 58 / Real.sqrt (9801^2-1) * (3640*1103/9801)) :
    Target := by
  unfold Target
  unfold Master coeff at hm
  rw [ha, constant_coeff, linear_coeff] at hm
  have hg : (1/(9801:ℝ)^2)/256 = 1/396^4 := by norm_num
  rw [hg] at hm
  convert hm using 1
  funext n
  rw [pow_mul (396:ℝ) 4 n, div_pow (1:ℝ) (396^4) n, one_pow]
  ring

end Ramanujan1103

