import Ramanujan1103.Bridge
import Ramanujan1103.Convergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Ramanujan1103
open Real Filter Topology Set

set_option maxHeartbeats 800000

/-- Normalized coefficients of the square series. -/
def c (n : ℕ) : ℝ := coeff n / 256 ^ n

def p (h : ℝ) : ℝ := 3 / 16 * zed h

/-- The hypergeometric candidate for the square of the integral. -/
def F (h : ℝ) : ℝ := ∑' n : ℕ, c n * zed h ^ n

theorem c_zero : c 0 = 1 := by
  simp [c, coeff]

theorem c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c coeff
  positivity

theorem c_pos (n : ℕ) : 0 < c n := by
  unfold c coeff
  positivity

theorem c_le_one (n : ℕ) : c n ≤ 1 := by
  unfold c coeff
  rw [div_le_one (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast factorial_bound n

theorem c_succ (n : ℕ) :
    c (n + 1) = c n * ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) *
      (4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 4) / (256 * ((n : ℝ) + 1) ^ 4)) := by
  unfold c coeff
  have hfac : (Nat.factorial (4 * (n + 1)) : ℝ) =
      (4 * (n : ℝ) + 4) * (4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 2) * (4 * (n : ℝ) + 1) *
        (Nat.factorial (4 * n) : ℝ) := by
    have h : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
    rw [h, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hnfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac, hnfac, pow_succ]
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : (256 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

theorem c_recur (n : ℕ) :
    4 * ((n : ℝ) + 1) ^ 3 * c (n + 1) =
      4 * ((n : ℝ) + 3 / 4) * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 4) * c n := by
  rw [c_succ n]
  field_simp
  ring

/-- The coefficient identity behind the third-order differential equation. -/
theorem c_ode (n : ℕ) :
    -8 * ((n : ℝ) + 1) ^ 3 * c (n + 1) +
        4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * c n =
      -(3 / 4) * (2 * (n : ℝ) + 1) * c n := by
  have h := c_recur n
  nlinarith

def F1 (h : ℝ) : ℝ := ∑' n : ℕ, -(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))

def F2 (h : ℝ) : ℝ := ∑' n : ℕ,
  c n * (4 * (n : ℝ) ^ 2 * zed h ^ n -
    2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed h ^ (n + 1))

def F3 (h : ℝ) : ℝ := ∑' n : ℕ,
  c n * (-8 * (n : ℝ) ^ 3 * zed h ^ n * vel h +
    4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * zed h ^ (n + 1) * vel h)

theorem abs_vel_le_one (h : ℝ) : |vel h| ≤ 1 := by
  have ha := alpha_range h
  have hpos : 0 < alpha h ^ 2 := sq_pos_of_pos ha.1
  have hlt : alpha h ^ 2 < 1 := by nlinarith [ha.1,ha.2]
  unfold vel
  rw [abs_le]
  constructor <;> linarith

theorem local_interval (h : ℝ) (hh : 0 < h) :
    ∃ ε > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ y ∈ Ioo (h - ε) (h + ε), 0 < y ∧ zed y ≤ q := by
  obtain ⟨ha, hb⟩ := zed_range hh
  let q : ℝ := (1 + zed h) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hzed_lt : zed h < q := by dsimp [q]; linarith
  have hev : ∀ᶠ y in 𝓝 h, 0 < y ∧ zed y < q := by
    filter_upwards [eventually_gt_nhds hh,
      (zed_cont.continuousAt (x := h)).tendsto.eventually (Iio_mem_nhds hzed_lt)] with y hy hz
    exact ⟨hy,hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ε, hε, q, hq0, hq1, fun y hy => ?_⟩
  have hdist : dist y h < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have h := hball hdist
  exact ⟨h.1, h.2.le⟩

theorem summable_F_term {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => c n * zed h ^ n) := by
  have hz := zed_range hh
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_geometric_of_lt_one hz.1.le hz.2)
  · exact mul_nonneg (c_nonneg n) (pow_nonneg hz.1.le n)
  · exact mul_le_of_le_one_left (pow_nonneg hz.1.le n) (c_le_one n)

theorem norm_F2_term_le (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ‖c n * (4 * (n : ℝ) ^ 2 * z ^ n -
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1))‖ ≤
      10 * (n : ℝ) ^ 2 * z ^ n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hzp : z ^ (n + 1) ≤ z ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg hz0 n]
    have h1 : ‖c n * (4 * (n : ℝ) ^ 2 * z ^ n -
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1))‖ ≤
        c n * (4 * (n : ℝ) ^ 2 * z ^ n +
          2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (c_nonneg n)]
      exact mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])) (c_nonneg n)
    have h2 : c n * (4 * (n : ℝ) ^ 2 * z ^ n +
          2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1)) ≤
        1 * (4 * (n : ℝ) ^ 2 * z ^ n +
          2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right (c_le_one n) (by positivity)
    have h3 : 1 * (4 * (n : ℝ) ^ 2 * z ^ n +
          2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1)) ≤
        10 * (n : ℝ) ^ 2 * z ^ n := by
      have hb : 2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ (n + 1) ≤
          2 * (n : ℝ) * (2 * (n : ℝ) + 1) * z ^ n :=
        mul_le_mul_of_nonneg_left hzp (by positivity)
      have hcoef : 2 * (n : ℝ) * (2 * (n : ℝ) + 1) ≤ 6 * (n : ℝ) ^ 2 := by
        have hle : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        nlinarith
      have hcoefq := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hz0 n)
      nlinarith
    exact le_trans h1 (le_trans h2 h3)

theorem norm_F1_term_le (n : ℕ) {z v : ℝ} (hz0 : 0 ≤ z) (_hz1 : z < 1) (hv : |v| ≤ 1) :
    ‖(c n * (-2 * (n : ℝ))) * (z ^ n * v)‖ ≤ 2 * (n : ℝ) * z ^ n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hc : |c n| ≤ 1 := by rw [abs_of_nonneg (c_nonneg n)]; exact c_le_one n
    rw [Real.norm_eq_abs]
    have h : |(c n * (-2 * (n : ℝ))) * (z ^ n * v)| =
        |c n| * (2 * (n : ℝ) * z ^ n * |v|) := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n),
        abs_of_nonneg (pow_nonneg hz0 n)]
      ring
    rw [h]
    calc |c n| * (2 * (n : ℝ) * z ^ n * |v|) ≤ 1 * (2 * (n : ℝ) * z ^ n * 1) := by
          have h1 : |c n| * (2 * (n : ℝ) * z ^ n * |v|) ≤
              1 * (2 * (n : ℝ) * z ^ n * |v|) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          have h2 : 2 * (n : ℝ) * z ^ n * |v| ≤ 2 * (n : ℝ) * z ^ n * 1 :=
            mul_le_mul_of_nonneg_left hv (by positivity)
          nlinarith
      _ = 2 * (n : ℝ) * z ^ n := by ring

theorem norm_F3_term_le (n : ℕ) {z v : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hv : |v| ≤ 1) :
    ‖c n * (-8 * (n : ℝ) ^ 3 * z ^ n * v +
      4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ (n + 1) * v)‖ ≤
      32 * (n : ℝ) ^ 3 * z ^ n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hzp : z ^ (n + 1) ≤ z ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg hz0 n]
    set X : ℝ := -8 * (n : ℝ) ^ 3 * z ^ n * v with hXdef
    set Y : ℝ := 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
      z ^ (n + 1) * v with hYdef
    have hX : ‖X‖ ≤ 8 * (n : ℝ) ^ 3 * z ^ n := by
      rw [Real.norm_eq_abs, hXdef]
      have h : |-8 * (n : ℝ) ^ 3 * z ^ n * v| = 8 * (n : ℝ) ^ 3 * z ^ n * |v| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 8),
          abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n),
          abs_of_nonneg (pow_nonneg hz0 n)]
      rw [h]
      calc 8 * (n : ℝ) ^ 3 * z ^ n * |v| ≤ 8 * (n : ℝ) ^ 3 * z ^ n * 1 :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = 8 * (n : ℝ) ^ 3 * z ^ n := by ring
    have hY : ‖Y‖ ≤ 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ n := by
      rw [Real.norm_eq_abs, hYdef]
      have h : |4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
          z ^ (n + 1) * v| =
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ (n + 1) * |v| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
          abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n),
          abs_of_nonneg (pow_nonneg hz0 (n + 1)),
          abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 1),
          abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      rw [h]
      calc 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ (n + 1) * |v|
          ≤ 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ (n + 1) * 1 :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ n := by
            have hv1 : 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
                z ^ (n + 1) * 1 = 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
                  z ^ (n + 1) := by ring
            rw [hv1]
            exact mul_le_mul_of_nonneg_left hzp (by positivity)
    have hstep1 : ‖c n * (X + Y)‖ ≤ c n * (‖X‖ + ‖Y‖) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (c_nonneg n)]
      exact mul_le_mul_of_nonneg_left (norm_add_le X Y) (c_nonneg n)
    have hstep2 : c n * (‖X‖ + ‖Y‖) ≤
        1 * (8 * (n : ℝ) ^ 3 * z ^ n +
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ n) := by
      have hsum := add_le_add hX hY
      calc c n * (‖X‖ + ‖Y‖) ≤ 1 * (‖X‖ + ‖Y‖) :=
            mul_le_mul_of_nonneg_right (c_le_one n) (by positivity)
        _ ≤ 1 * (8 * (n : ℝ) ^ 3 * z ^ n +
            4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ n) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hstep3 : 1 * (8 * (n : ℝ) ^ 3 * z ^ n +
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * z ^ n) ≤
        32 * (n : ℝ) ^ 3 * z ^ n := by
      have hcoef : 4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ≤
          24 * (n : ℝ) ^ 3 := by
        have h2 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by nlinarith
        have h3 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by nlinarith
        have h4 : (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (3 * (n : ℝ)) * (2 * (n : ℝ)) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
        nlinarith
      have hcoefq := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hz0 n)
      nlinarith
    exact le_trans hstep1 (le_trans hstep2 hstep3)

theorem summable_F2_term {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => c n * (4 * (n : ℝ) ^ 2 * zed h ^ n -
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed h ^ (n + 1))) := by
  have hz := zed_range hh
  have hgeom : Summable (fun n : ℕ => 10 * (n : ℝ) ^ 2 * zed h ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2)).mul_left 10
    simpa [mul_assoc] using this
  exact Summable.of_norm_bounded hgeom (fun n => norm_F2_term_le n hz.1.le hz.2)

theorem summable_F1_term {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => (c n * (-2 * (n : ℝ))) * (zed h ^ n * vel h)) := by
  have hz := zed_range hh
  have hgeom : Summable (fun n : ℕ => 2 * (n : ℝ) * zed h ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2)).mul_left 2
    simpa [pow_one, mul_assoc] using this
  exact Summable.of_norm_bounded hgeom
    (fun n => norm_F1_term_le n hz.1.le hz.2 (abs_vel_le_one h))

theorem summable_F3_term {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => c n * (-8 * (n : ℝ) ^ 3 * zed h ^ n * vel h +
      4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * zed h ^ (n + 1) * vel h)) := by
  have hz := zed_range hh
  have hgeom : Summable (fun n : ℕ => 32 * (n : ℝ) ^ 3 * zed h ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2)).mul_left 32
    simpa [mul_assoc] using this
  exact Summable.of_norm_bounded hgeom
    (fun n => norm_F3_term_le n hz.1.le hz.2 (abs_vel_le_one h))

theorem summable_c_pow_mul (k : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => c n * ((n : ℝ) ^ k * zed h ^ n)) := by
  have hz := zed_range hh
  have hgeom : Summable (fun n : ℕ => (n : ℝ) ^ k * zed h ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (by
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2)
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (c_nonneg n),
    abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg hz.1.le n))]
  exact mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg hz.1.le n)) (c_le_one n)

theorem summable_c_pow_mul_succ (k : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℕ => c n * ((n : ℝ) ^ k * zed h ^ (n + 1))) := by
  have := (summable_c_pow_mul k hh).mul_left (zed h)
  refine this.congr (fun n => ?_)
  rw [pow_succ]
  ring

def pd (h : ℝ) : ℝ := -3 / 8 * zed h * vel h

theorem p_deriv (h : ℝ) : HasDerivAt p (pd h) h := by
  have h := (zed_deriv h).const_mul (3 / 16 : ℝ)
  convert h using 1
  unfold pd
  ring

theorem F3_eq (h : ℝ) (hh : 0 < h) :
    F3 h = 4 * p h * F1 h + 2 * pd h * F h := by
  let A : ℕ → ℝ := fun n => c n * (-8 * (n : ℝ) ^ 3 * zed h ^ n)
  let B : ℕ → ℝ := fun n =>
    c n * (4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * zed h ^ (n + 1))
  have hA : Summable A := by
    have h := (summable_c_pow_mul 3 hh).mul_left (-8)
    refine h.congr (fun n => ?_)
    simp only [A]
    ring
  have hB : Summable B := by
    have h1 := (summable_c_pow_mul_succ 3 hh).mul_left 8
    have h2 := (summable_c_pow_mul_succ 2 hh).mul_left 12
    have h3 := (summable_c_pow_mul_succ 1 hh).mul_left 4
    have h := (h1.add h2).add h3
    refine h.congr (fun n => ?_)
    simp only [B]
    ring
  have hAsh : Summable (fun n : ℕ => A (n + 1)) := (summable_nat_add_iff 1).mpr hA
  have hAshift : ∑' n : ℕ, A n = ∑' n : ℕ, A (n + 1) := by
    rw [hA.tsum_eq_zero_add]
    simp [A]
  have hpoint : ∀ n : ℕ, A (n + 1) + B n =
      -(3 / 4) * (2 * (n : ℝ) + 1) * c n * zed h ^ (n + 1) := by
    intro n
    have hc := c_ode n
    simp only [A, B, Nat.cast_add, Nat.cast_one]
    linear_combination (zed h ^ (n + 1)) * hc
  have hF3 : F3 h = vel h *
      ∑' n : ℕ, -(3 / 4) * (2 * (n : ℝ) + 1) * c n * zed h ^ (n + 1) := by
    unfold F3
    calc
      ∑' n : ℕ, c n * (-8 * (n : ℝ) ^ 3 * zed h ^ n * vel h +
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
            zed h ^ (n + 1) * vel h)
          = ∑' n : ℕ, vel h * (A n + B n) := by
              apply tsum_congr
              intro n
              simp only [A, B]
              ring
      _ = vel h * ∑' n : ℕ, (A n + B n) := tsum_mul_left
      _ = vel h * (∑' n : ℕ, A n + ∑' n : ℕ, B n) := by rw [hA.tsum_add hB]
      _ = vel h * (∑' n : ℕ, A (n + 1) + ∑' n : ℕ, B n) := by rw [hAshift]
      _ = vel h * ∑' n : ℕ, (A (n + 1) + B n) := by rw [← hAsh.tsum_add hB]
      _ = vel h * ∑' n : ℕ, -(3 / 4) * (2 * (n : ℝ) + 1) * c n * zed h ^ (n + 1) := by
            congr 1
            exact tsum_congr hpoint
  let S1 : ℝ := ∑' n : ℕ, c n * ((n : ℝ) * zed h ^ n)
  have hS1s : Summable (fun n : ℕ => c n * ((n : ℝ) * zed h ^ n)) := by
    have h := summable_c_pow_mul 1 hh
    simpa [pow_one] using h
  let A1 : ℕ → ℝ := fun n => c n * ((n : ℝ) * zed h ^ (n + 1))
  let B1 : ℕ → ℝ := fun n => c n * zed h ^ (n + 1)
  have hA1 : Summable A1 := by
    have h := summable_c_pow_mul_succ 1 hh
    simpa [A1, pow_one] using h
  have hB1 : Summable B1 := by
    have h := summable_c_pow_mul_succ 0 hh
    simpa [B1, pow_zero, one_mul] using h
  have hF1 : F1 h = -2 * vel h * S1 := by
    unfold F1
    calc
      ∑' n : ℕ, -(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))
          = ∑' n : ℕ, (-2 * vel h) * (c n * ((n : ℝ) * zed h ^ n)) := by
              apply tsum_congr
              intro n
              ring
      _ = (-2 * vel h) * S1 := tsum_mul_left
  have hzS1 : zed h * S1 = ∑' n : ℕ, A1 n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [A1]
    rw [pow_succ]
    ring
  have hzF : zed h * F h = ∑' n : ℕ, B1 n := by
    change zed h * (∑' n : ℕ, c n * zed h ^ n) = ∑' n : ℕ, B1 n
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [B1]
    rw [pow_succ]
    ring
  have hD : ∑' n : ℕ, -(3 / 4) * (2 * (n : ℝ) + 1) * c n * zed h ^ (n + 1) =
      (-3 / 2) * (∑' n : ℕ, A1 n) + (-3 / 4) * (∑' n : ℕ, B1 n) := by
    have hf : Summable (fun n : ℕ => (-3 / 2) * A1 n) := hA1.mul_left _
    have hg : Summable (fun n : ℕ => (-3 / 4) * B1 n) := hB1.mul_left _
    rw [← tsum_mul_left (f := A1) (a := (-3 / 2)),
      ← tsum_mul_left (f := B1) (a := (-3 / 4)), ← hf.tsum_add hg]
    apply tsum_congr
    intro n
    simp only [A1, B1]
    ring
  have hEq : 4 * p h * F1 h + 2 * pd h * F h =
      (-3 / 2) * vel h * (zed h * S1) + (-3 / 4) * vel h * (zed h * F h) := by
    unfold p pd
    rw [hF1]
    ring
  rw [hzS1, hzF] at hEq
  rw [hF3]
  rw [hEq, hD]
  ring

theorem deriv_F_term (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t => c n * zed t ^ n)
      (c n * ((n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y))) y := by
  exact ((zed_deriv y).pow n).const_mul (c n)

theorem deriv_F1_term (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t => (c n * (-2 * (n : ℝ))) * (zed t ^ n * vel t))
      (c n * (4 * (n : ℝ) ^ 2 * zed y ^ n -
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed y ^ (n + 1))) y := by
  have hz := (zed_deriv y).pow n
  have hv := vel_deriv y
  have h := (hz.mul hv).const_mul (c n * (-2 * (n : ℝ)))
  simp only [Pi.pow_apply] at h
  convert h using 1
  by_cases hn : n = 0
  · subst n
    simp
  · have hzpow : zed y ^ (n - 1) * zed y = zed y ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    have hv2 : vel y * vel y = 1 - zed y := by
      rw [← sq, vel_sq]
    have hinner : (n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y) * vel y +
        zed y ^ n * zed y =
        -2 * (n : ℝ) * zed y ^ n + (2 * (n : ℝ) + 1) * zed y ^ (n + 1) := by
      have h1 : (n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y) * vel y =
          -2 * (n : ℝ) * (zed y ^ (n - 1) * zed y) * (vel y * vel y) := by ring
      have h2 : zed y ^ n * zed y = zed y ^ (n + 1) := (pow_succ (zed y) n).symm
      rw [h1, hzpow, hv2, h2]
      ring
    rw [hinner]
    ring

theorem deriv_F2_term (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t => c n * (4 * (n : ℝ) ^ 2 * zed t ^ n -
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed t ^ (n + 1)))
      (c n * (-8 * (n : ℝ) ^ 3 * zed y ^ n * vel y +
        4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
          zed y ^ (n + 1) * vel y)) y := by
  have h1 : HasDerivAt (fun t => 4 * (n : ℝ) ^ 2 * zed t ^ n)
      (4 * (n : ℝ) ^ 2 * ((n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y))) y := by
    simpa only [Pi.pow_apply] using ((zed_deriv y).pow n).const_mul (4 * (n : ℝ) ^ 2)
  have h2 : HasDerivAt (fun t => 2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed t ^ (n + 1))
      (2 * (n : ℝ) * (2 * (n : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) * zed y ^ n * (-2 * zed y * vel y))) y := by
    have := ((zed_deriv y).pow (n + 1)).const_mul (2 * (n : ℝ) * (2 * (n : ℝ) + 1))
    simpa only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using this
  have h := (h1.sub h2).const_mul (c n)
  simp only [Nat.cast_add, Nat.cast_one] at h
  convert h using 1
  by_cases hn : n = 0
  · subst n
    simp
  · have hzpow : zed y ^ (n - 1) * zed y = zed y ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    have hzpow1 : zed y ^ (n + 1) = zed y ^ n * zed y := pow_succ _ _
    rw [hzpow1, ← hzpow]
    ring

theorem F1_eq (h : ℝ) :
    F1 h = ∑' n : ℕ, c n * ((n : ℝ) * zed h ^ (n - 1) * (-2 * zed h * vel h)) := by
  unfold F1
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst n
    simp
  · have hzpow : zed h ^ (n - 1) * zed h = zed h ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    rw [← hzpow]
    ring

theorem F_hasDerivAt (h : ℝ) (hh : 0 < h) : HasDerivAt F (F1 h) h := by
  obtain ⟨ε, hε, q, hq0, hq1, hloc⟩ := local_interval h hh
  have hu : Summable (fun n : ℕ => 2 * (n : ℝ) * q ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hq0.le]; exact hq1)).mul_left 2
    simpa [pow_one, mul_assoc] using this
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (h - ε) (h + ε) →
      ‖c n * ((n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y))‖ ≤
        2 * (n : ℝ) * q ^ n := by
    intro n y hy
    obtain ⟨hy0, hzy⟩ := hloc y hy
    have hz0 : 0 ≤ zed y := (zed_range hy0).1.le
    calc
      ‖c n * ((n : ℝ) * zed y ^ (n - 1) * (-2 * zed y * vel y))‖
          = |c n| * ((n : ℝ) * |zed y| ^ (n - 1) * (2 * |zed y| * |vel y|)) := by
            simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
              abs_of_nonneg (c_nonneg n),
              abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n),
              abs_of_nonneg hz0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ 1 * ((n : ℝ) * q ^ (n - 1) * (2 * q * 1)) := by
            have hc : |c n| ≤ 1 := by rw [abs_of_nonneg (c_nonneg n)]; exact c_le_one n
            have hzp : |zed y| ^ (n - 1) ≤ q ^ (n - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg hz0]; exact hzy) _
            have hzq : |zed y| ≤ q := by rw [abs_of_nonneg hz0]; exact hzy
            have hv : |vel y| ≤ 1 := abs_vel_le_one y
            gcongr
      _ = 2 * (n : ℝ) * q ^ n := by
            cases n with
            | zero => simp
            | succ m => rw [pow_succ]; simp only [Nat.succ_sub_one]; ring
  have hder := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => 2 * (n : ℝ) * q ^ n)
    hu isOpen_Ioo isPreconnected_Ioo (fun n y _ => deriv_F_term n y) hbound
    (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
    (summable_F_term hh) (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
  convert hder using 1
  exact F1_eq h

theorem F1_hasDerivAt (h : ℝ) (hh : 0 < h) : HasDerivAt F1 (F2 h) h := by
  obtain ⟨ε, hε, q, hq0, hq1, hloc⟩ := local_interval h hh
  have hu : Summable (fun n : ℕ => 10 * (n : ℝ) ^ 2 * q ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hq0.le]; exact hq1)).mul_left 10
    simpa [mul_assoc] using this
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (h - ε) (h + ε) →
      ‖c n * (4 * (n : ℝ) ^ 2 * zed y ^ n -
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) * zed y ^ (n + 1))‖ ≤
        10 * (n : ℝ) ^ 2 * q ^ n := by
    intro n y hy
    obtain ⟨hy0, hzy⟩ := hloc y hy
    have hz0 : 0 ≤ zed y := (zed_range hy0).1.le
    have hzy1 : zed y < 1 := lt_of_le_of_lt hzy hq1
    have h := norm_F2_term_le n hz0 hzy1
    have hpow : zed y ^ n ≤ q ^ n := pow_le_pow_left₀ hz0 hzy n
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 2)
    nlinarith
  have hder := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => 10 * (n : ℝ) ^ 2 * q ^ n)
    hu isOpen_Ioo isPreconnected_Ioo (fun n y _ => deriv_F1_term n y) hbound
    (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
    (summable_F1_term hh) (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
  simpa [F1, F2] using hder

theorem F2_hasDerivAt (h : ℝ) (hh : 0 < h) : HasDerivAt F2 (F3 h) h := by
  obtain ⟨ε, hε, q, hq0, hq1, hloc⟩ := local_interval h hh
  have hu : Summable (fun n : ℕ => 32 * (n : ℝ) ^ 3 * q ^ n) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (by
      rw [Real.norm_eq_abs, abs_of_nonneg hq0.le]; exact hq1)).mul_left 32
    simpa [mul_assoc] using this
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (h - ε) (h + ε) →
      ‖c n * (-8 * (n : ℝ) ^ 3 * zed y ^ n * vel y +
        4 * (n : ℝ) * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) *
          zed y ^ (n + 1) * vel y)‖ ≤
        32 * (n : ℝ) ^ 3 * q ^ n := by
    intro n y hy
    obtain ⟨hy0, hzy⟩ := hloc y hy
    have hz0 : 0 ≤ zed y := (zed_range hy0).1.le
    have hzy1 : zed y < 1 := lt_of_le_of_lt hzy hq1
    have h := norm_F3_term_le n hz0 hzy1 (abs_vel_le_one y)
    have hpow : zed y ^ n ≤ q ^ n := pow_le_pow_left₀ hz0 hzy n
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 3)
    nlinarith
  have hder := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ => 32 * (n : ℝ) ^ 3 * q ^ n)
    hu isOpen_Ioo isPreconnected_Ioo (fun n y _ => deriv_F2_term n y) hbound
    (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
    (summable_F2_term hh) (show h ∈ Ioo (h - ε) (h + ε) by constructor <;> linarith)
  simpa [F2, F3] using hder

theorem zed_tendsto_zero : Tendsto zed atTop (𝓝 0) := by
  have hdiv : Tendsto (fun h : ℝ => exp h / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2) Real.tendsto_exp_atTop
  have hcosh : Tendsto (fun h : ℝ => cosh h) atTop atTop := by
    refine tendsto_atTop_mono (fun h => ?_) hdiv
    rw [Real.cosh_eq]
    have := Real.exp_pos (-h)
    linarith
  have hsq : Tendsto (fun h : ℝ => ((cosh h)⁻¹) ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa using (hcosh.inv_tendsto_atTop).pow 2
  refine hsq.congr' (Eventually.of_forall fun h => ?_)
  rw [zed_cosh h, one_div, ← inv_pow]

theorem F_tendsto_one : Tendsto F atTop (𝓝 1) := by
  have hz := zed_tendsto_zero
  have hlim : Tendsto (fun h : ℝ => zed h / (1 - zed h)) atTop (𝓝 0) := by
    have hden : Tendsto (fun h : ℝ => 1 - zed h) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz
    simpa using hz.div hden (by norm_num)
  have hbound : ∀ᶠ h in atTop, |F h - 1| ≤ zed h / (1 - zed h) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    have hzv := zed_range hh
    have hz0 := hzv.1.le
    have hF := summable_F_term hh
    have htail : Summable (fun n : ℕ => c (n + 1) * zed h ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hF
    have hgeom_summ : Summable (fun n : ℕ => zed h ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one hz0 hzv.2).mul_left (zed h)
      refine this.congr (fun n => ?_)
      rw [pow_succ]
      ring
    have hsplit : F h = 1 + ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) := by
      unfold F
      rw [hF.tsum_eq_zero_add]
      simp [c_zero]
    have hnonneg : 0 ≤ ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) :=
      tsum_nonneg fun n => mul_nonneg (c_nonneg _) (pow_nonneg hz0 _)
    have hle : ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) ≤ ∑' n : ℕ, zed h ^ (n + 1) :=
      Summable.tsum_le_tsum (fun n => mul_le_of_le_one_left (pow_nonneg hz0 _) (c_le_one _))
        htail hgeom_summ
    have hgeom_tsum : ∑' n : ℕ, zed h ^ (n + 1) = zed h / (1 - zed h) := by
      have h1 : (fun n : ℕ => zed h ^ (n + 1)) = fun n => zed h * zed h ^ n := by
        funext n
        rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hz0 hzv.2, div_eq_mul_inv]
    rw [show F h - 1 = ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) by rw [hsplit]; ring,
      abs_of_nonneg hnonneg]
    exact hle.trans (le_of_eq hgeom_tsum)
  have habs : Tendsto (fun h : ℝ => |F h - 1|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun h => abs_nonneg _) hbound hlim
  have hsub : Tendsto (fun h : ℝ => F h - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  have := hsub.add (tendsto_const_nhds (x := (1:ℝ)))
  simpa using this

theorem F1_tendsto_zero : Tendsto F1 atTop (𝓝 0) := by
  have hz := zed_tendsto_zero
  have hbound : ∀ᶠ h in atTop, ‖F1 h‖ ≤ 2 * zed h / (1 - zed h) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    have hzv := zed_range hh
    have hz0 := hzv.1.le
    have hsumm : Summable (fun n : ℕ =>
        -(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))) := by
      have h := summable_F1_term (h := h) hh
      refine h.congr (fun n => ?_)
      ring
    have hnorm_summ : Summable (fun n : ℕ =>
        ‖-(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))‖) := hsumm.norm
    have hterm : ∀ n : ℕ,
        ‖-(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))‖ ≤ 2 * (n : ℝ) * zed h ^ n := by
      intro n
      have hbnd := norm_F1_term_le n hz0 hzv.2 (abs_vel_le_one h)
      have heq : -(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h)) =
          (c n * (-2 * (n : ℝ))) * (zed h ^ n * vel h) := by ring
      rw [heq]
      exact hbnd
    have hgeom_summ : Summable (fun n : ℕ => 2 * (n : ℝ) * zed h ^ n) := by
      have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by
        rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hzv.2)).mul_left 2
      simpa [pow_one, mul_assoc] using h
    have hgeom_val : ∑' n : ℕ, 2 * (n : ℝ) * zed h ^ n =
        2 * zed h / (1 - zed h) ^ 2 := by
      have hg := tsum_coe_mul_geometric_of_norm_lt_one (r := zed h) (by
        rw [Real.norm_eq_abs, abs_of_nonneg hz0]; exact hzv.2)
      rw [show (fun n : ℕ => 2 * (n : ℝ) * zed h ^ n) =
          fun n : ℕ => 2 * ((n : ℝ) * zed h ^ n) by funext n; ring,
        tsum_mul_left, hg]
      ring
    calc
      ‖F1 h‖ ≤ ∑' n : ℕ, ‖-(c n * (2 * (n : ℝ)) * (zed h ^ n * vel h))‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' n : ℕ, 2 * (n : ℝ) * zed h ^ n :=
        Summable.tsum_le_tsum hterm hnorm_summ hgeom_summ
      _ = 2 * zed h / (1 - zed h) ^ 2 := hgeom_val
  have hcont : Tendsto (fun z : ℝ => 2 * z / (1 - z) ^ 2) (𝓝 0) (𝓝 0) := by
    have hnum : Tendsto (fun z : ℝ => 2 * z) (𝓝 0) (𝓝 0) := by
      have hid : Tendsto (fun z : ℝ => z) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := tendsto_id
      have := hid.const_mul (2:ℝ)
      simpa using this
    have hden : Tendsto (fun z : ℝ => (1 - z) ^ 2) (𝓝 0) (𝓝 1) := by
      have hid : Tendsto (fun z : ℝ => z) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := tendsto_id
      have hconst : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝 (0:ℝ)) (𝓝 (1:ℝ)) :=
        tendsto_const_nhds
      have hbase : Tendsto (fun z : ℝ => 1 - z) (𝓝 (0:ℝ)) (𝓝 (1 - 0)) :=
        hconst.sub hid
      simpa using hbase.pow 2
    simpa using hnum.div hden (by norm_num : (1:ℝ) ≠ 0)
  have hlim : Tendsto (fun h : ℝ => 2 * zed h / (1 - zed h) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hcont.comp hz
  have hnorm : Tendsto (fun h : ℝ => ‖F1 h‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) hbound hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact hnorm

theorem F_ge_one {h : ℝ} (hh : 0 < h) : 1 ≤ F h := by
  have hzv := zed_range hh
  have hF := summable_F_term hh
  have hsplit : F h = 1 + ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) := by
    unfold F
    rw [hF.tsum_eq_zero_add]
    simp [c_zero]
  have hnonneg : 0 ≤ ∑' n : ℕ, c (n + 1) * zed h ^ (n + 1) :=
    tsum_nonneg fun n => mul_nonneg (c_nonneg _) (pow_nonneg hzv.1.le _)
  linarith

def Q (h : ℝ) : ℝ := (2 * F h) * F2 h - F1 h ^ 2 - (4 * p h) * F h ^ 2

theorem Q_deriv {h : ℝ} (hh : 0 < h) : HasDerivAt Q 0 h := by
  have hF := F_hasDerivAt h hh
  have hF1 := F1_hasDerivAt h hh
  have hF2 := F2_hasDerivAt h hh
  have hp := p_deriv h
  have hA : HasDerivAt (fun t => (2 * F t) * F2 t)
      ((2 * F1 h) * F2 h + (2 * F h) * F3 h) h :=
    (hF.const_mul 2).mul hF2
  have hB : HasDerivAt (fun t => F1 t ^ 2) ((2 : ℕ) * F1 h ^ (2 - 1) * F2 h) h :=
    hF1.pow 2
  have hC : HasDerivAt (fun t => (4 * p t) * F t ^ 2)
      ((4 * pd h) * F h ^ 2 + (4 * p h) * ((2 : ℕ) * F h ^ (2 - 1) * F1 h)) h :=
    (hp.const_mul 4).mul (hF.pow 2)
  have hQ := (hA.sub hB).sub hC
  convert hQ using 1
  rw [F3_eq h hh]
  unfold p pd
  ring

theorem Q_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Q a = Q b := by
  have hdiff : DifferentiableOn ℝ Q (Ioi 0) := by
    intro x hx
    exact (Q_deriv hx).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv Q) 0 (Ioi 0) := by
    intro x hx
    exact (Q_deriv hx).deriv
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero ha hb

theorem Q_one_zero : Q 1 = 0 := by
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := zed_tendsto_zero.const_mul (3 / 16 : ℝ)
    simpa [p] using h
  have hformula : ∀ᶠ h in atTop, F2 h =
      (Q 1 + F1 h ^ 2 + 4 * p h * F h ^ 2) / (2 * F h) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    have hQ := Q_const hh (by norm_num : (0:ℝ) < 1)
    have hFge := F_ge_one hh
    have hFne : F h ≠ 0 := by linarith
    unfold Q at hQ ⊢
    rw [eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hFne)]
    nlinarith
  have hprod : Tendsto (fun h : ℝ => p h * F h ^ 2) atTop (𝓝 0) := by
    have := hp.mul (F_tendsto_one.pow 2)
    simpa using this
  have hpad : Tendsto (fun h : ℝ => 4 * p h * F h ^ 2) atTop (𝓝 0) := by
    have := hprod.const_mul 4
    simpa [mul_assoc] using this
  have hnum : Tendsto (fun h : ℝ => Q 1 + F1 h ^ 2 + 4 * p h * F h ^ 2)
      atTop (𝓝 (Q 1)) := by
    have hF1sq := F1_tendsto_zero.pow 2
    have := ((tendsto_const_nhds (x := Q 1)).add hF1sq).add hpad
    simpa [add_assoc] using this
  have hden : Tendsto (fun h : ℝ => 2 * F h) atTop (𝓝 2) := by
    have := F_tendsto_one.const_mul 2
    simpa using this
  have hlimformula : Tendsto (fun h : ℝ =>
      (Q 1 + F1 h ^ 2 + 4 * p h * F h ^ 2) / (2 * F h)) atTop (𝓝 (Q 1 / 2)) := by
    have := hnum.div hden (by norm_num : (2:ℝ) ≠ 0)
    simpa using this
  have hF2lim : Tendsto F2 atTop (𝓝 (Q 1 / 2)) :=
    hlimformula.congr' (hformula.mono fun h hh => hh.symm)
  by_contra hq
  have hqabs : 0 < |Q 1| := abs_pos.mpr hq
  have hqpos : (0:ℝ) < |Q 1| / 4 := by linarith
  have hlt : |Q 1| / 4 < |Q 1 / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hev_abs : ∀ᶠ h in atTop, |Q 1| / 4 < |F2 h| :=
    hF2lim.abs.eventually (Ioi_mem_nhds hlt)
  have hxi : ∀ h : ℝ, ∃ ξ : ℝ, 0 < h →
      h < ξ ∧ ξ < 2 * h ∧ F2 ξ = (F1 (2 * h) - F1 h) / h := by
    intro h
    by_cases hh : 0 < h
    · have hcont : ContinuousOn F1 (Icc h (2 * h)) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hh hx.1
        exact (F1_hasDerivAt x hxpos).continuousAt.continuousWithinAt
      have hder : ∀ x ∈ Ioo h (2 * h), HasDerivAt F1 (F2 x) x := by
        intro x hx
        exact F1_hasDerivAt x (lt_trans hh hx.1)
      obtain ⟨ξ, hξ, hval⟩ :=
        exists_hasDerivAt_eq_slope F1 F2 (by linarith : h < 2 * h) hcont hder
      refine ⟨ξ, fun _ => ⟨hξ.1, hξ.2, ?_⟩⟩
      have he : 2 * h - h = h := by ring
      simpa [he] using hval
    · exact ⟨h, fun hpos => (hh hpos).elim⟩
  let ξ : ℝ → ℝ := fun h => Classical.choose (hxi h)
  have hξprop : ∀ h : ℝ, 0 < h →
      h < ξ h ∧ ξ h < 2 * h ∧ F2 (ξ h) = (F1 (2 * h) - F1 h) / h := by
    intro h hh
    exact Classical.choose_spec (hxi h) hh
  have hu2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_atTop_mono' atTop (show ∀ᶠ x : ℝ in atTop, id x ≤ 2 * x from
      (eventually_ge_atTop (0:ℝ)).mono fun x hx => by dsimp; linarith) tendsto_id
  have hdiff : Tendsto (fun h : ℝ => F1 (2 * h) - F1 h) atTop (𝓝 0) := by
    have := (F1_tendsto_zero.comp hu2).sub F1_tendsto_zero
    simpa using this
  have hdiffabs : Tendsto (fun h : ℝ => |F1 (2 * h) - F1 h|) atTop (𝓝 0) := by
    have := hdiff.abs
    simpa using this
  have hRHS : Tendsto (fun h : ℝ => |F1 (2 * h) - F1 h| / h) atTop (𝓝 0) :=
    hdiffabs.div_atTop tendsto_id
  obtain ⟨H, hH⟩ := eventually_atTop.mp hev_abs
  have hevxi : ∀ᶠ h in atTop, |Q 1| / 4 < |F2 (ξ h)| := by
    filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0:ℝ)] with h hh hpos
    exact hH (ξ h) (le_trans hh (hξprop h hpos).1.le)
  have heqxi : ∀ᶠ h in atTop, |F2 (ξ h)| = |F1 (2 * h) - F1 h| / h := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hpos
    rw [(hξprop h hpos).2.2, abs_div, abs_of_pos hpos]
  have hsmall : ∀ᶠ h in atTop, |F1 (2 * h) - F1 h| / h < |Q 1| / 4 :=
    hRHS.eventually (Iio_mem_nhds hqpos)
  have hfalse : ∀ᶠ _h : ℝ in atTop, False := by
    filter_upwards [hevxi, heqxi, hsmall] with h h1 h2 h3
    rw [h2] at h1
    exact (lt_asymm h1) h3
  obtain ⟨h, hc⟩ := hfalse.exists
  exact hc

theorem Q_eq_zero {h : ℝ} (hh : 0 < h) : Q h = 0 := by
  rw [Q_const hh (by norm_num : (0:ℝ) < 1)]
  exact Q_one_zero

def VSQ (h : ℝ) : ℝ := √(F h)
def VSQd (h : ℝ) : ℝ := F1 h / (2 * VSQ h)
def wrv (h : ℝ) : ℝ := VSQd h * W h - VSQ h * Wd h
def phi (h : ℝ) : ℝ := VSQ h / W h

theorem VSQ_sq {h : ℝ} (hh : 0 < h) : VSQ h ^ 2 = F h := by
  unfold VSQ
  rw [Real.sq_sqrt]
  exact le_of_lt (by have := F_ge_one hh; linarith)

theorem VSQ_pos {h : ℝ} (hh : 0 < h) : 0 < VSQ h := by
  unfold VSQ
  exact Real.sqrt_pos.mpr (by have := F_ge_one hh; linarith)

theorem VSQ_deriv {h : ℝ} (hh : 0 < h) : HasDerivAt VSQ (VSQd h) h := by
  have hF := F_hasDerivAt h hh
  have hpos : F h ≠ 0 := by have := F_ge_one hh; linarith
  simpa [VSQ, VSQd] using hF.sqrt hpos

theorem VSQd_deriv {h : ℝ} (hh : 0 < h) : HasDerivAt VSQd (p h * VSQ h) h := by
  have hV := VSQ_deriv hh
  have hF1 := F1_hasDerivAt h hh
  have hVpos := VSQ_pos hh
  have hden : 2 * VSQ h ≠ 0 := by positivity
  have hVne : VSQ h ≠ 0 := hVpos.ne'
  have hVsq : VSQ h ^ 2 = F h := VSQ_sq hh
  have hQ : Q h = 0 := Q_eq_zero hh
  unfold Q at hQ
  have hdiv := hF1.div (hV.const_mul 2) hden
  convert hdiv using 1
  symm
  calc
      (F2 h * (2 * VSQ h) - F1 h * (2 * VSQd h)) / (2 * VSQ h) ^ 2
          = (2 * F2 h * VSQ h ^ 2 - F1 h ^ 2) / (4 * VSQ h ^ 3) := by
              unfold VSQd
              field_simp [hden, hVne]
              ring
      _ = (2 * F2 h * F h - F1 h ^ 2) / (4 * VSQ h ^ 3) := by rw [hVsq]
      _ = (4 * p h * F h ^ 2) / (4 * VSQ h ^ 3) := by
              congr 1
              nlinarith
      _ = p h * VSQ h := by
              rw [← hVsq]
              field_simp [hVne]

theorem wrv_deriv {h : ℝ} (hh : 0 < h) : HasDerivAt wrv 0 h := by
  have hv1 := VSQd_deriv hh
  have hV := VSQ_deriv hh
  have hW := W_deriv h
  have hWd := W_ode h
  have hA := hv1.mul hW
  have hB := hV.mul hWd
  have h := hA.sub hB
  convert h using 1
  unfold p
  ring

theorem wrv_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : wrv a = wrv b := by
  have hdiff : DifferentiableOn ℝ wrv (Ioi 0) := by
    intro x hx
    exact (wrv_deriv hx).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv wrv) 0 (Ioi 0) := by
    intro x hx
    exact (wrv_deriv hx).deriv
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero ha hb

theorem phi_deriv {h : ℝ} (hh : 0 < h) : HasDerivAt phi (wrv 1 / W h ^ 2) h := by
  have hdiv := (VSQ_deriv hh).div (W_deriv h) (W_pos h).ne'
  convert hdiv using 1
  have hw := wrv_const hh (by norm_num : (0:ℝ) < 1)
  unfold wrv at hw ⊢
  rw [hw]

theorem phi_tendsto_one : Tendsto phi atTop (𝓝 1) := by
  have hV : Tendsto VSQ atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp F_tendsto_one
    simpa [VSQ] using h
  have := hV.div W_one (by norm_num : (1:ℝ) ≠ 0)
  simpa [phi] using this

theorem wrv_one_zero : wrv 1 = 0 := by
  have hphi := phi_tendsto_one
  have hder : ∀ h : ℝ, 0 < h → HasDerivAt phi (wrv 1 / W h ^ 2) h := fun h hh => phi_deriv hh
  have hu2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_atTop_mono' atTop (show ∀ᶠ x : ℝ in atTop, id x ≤ 2 * x from
      (eventually_ge_atTop (0:ℝ)).mono fun x hx => by dsimp; linarith) tendsto_id
  have hphi2 : Tendsto (fun h : ℝ => phi (2 * h)) atTop (𝓝 1) := hphi.comp hu2
  have hnum : Tendsto (fun h : ℝ => phi (2 * h) - phi h) atTop (𝓝 0) := by
    have := hphi2.sub hphi
    simpa using this
  have hnumabs : Tendsto (fun h : ℝ => |phi (2 * h) - phi h|) atTop (𝓝 0) := by
    have := hnum.abs
    simpa using this
  have hRHS : Tendsto (fun h : ℝ => |phi (2 * h) - phi h| / h) atTop (𝓝 0) :=
    hnumabs.div_atTop tendsto_id
  by_contra hc
  have hcabs : 0 < |wrv 1| := abs_pos.mpr hc
  have hqpos : 0 < |wrv 1| / 4 := by linarith
  have hlt : |wrv 1| / 4 < |wrv 1| := by linarith
  have hlim : Tendsto (fun h : ℝ => wrv 1 / W h ^ 2) atTop (𝓝 (wrv 1)) := by
    have := (tendsto_const_nhds (x := wrv 1)).div (W_one.pow 2) (by norm_num : (1:ℝ) ^ 2 ≠ 0)
    simpa using this
  have hev_abs : ∀ᶠ h in atTop, |wrv 1| / 4 < |wrv 1 / W h ^ 2| :=
    hlim.abs.eventually (Ioi_mem_nhds hlt)
  have hxi : ∀ h : ℝ, ∃ ξ : ℝ, 0 < h →
      h < ξ ∧ ξ < 2 * h ∧ wrv 1 / W ξ ^ 2 = (phi (2 * h) - phi h) / h := by
    intro h
    by_cases hh : 0 < h
    · have hcont : ContinuousOn phi (Icc h (2 * h)) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hh hx.1
        exact (hder x hxpos).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo h (2 * h), HasDerivAt phi (wrv 1 / W x ^ 2) x := by
        intro x hx
        exact hder x (lt_trans hh hx.1)
      obtain ⟨ξ, hξ, hval⟩ :=
        exists_hasDerivAt_eq_slope phi (fun x => wrv 1 / W x ^ 2) (by linarith) hcont hd
      refine ⟨ξ, fun _ => ⟨hξ.1, hξ.2, ?_⟩⟩
      have he : 2 * h - h = h := by ring
      simpa [he] using hval
    · exact ⟨h, fun hpos => (hh hpos).elim⟩
  let ξ : ℝ → ℝ := fun h => Classical.choose (hxi h)
  have hξprop : ∀ h : ℝ, 0 < h →
      h < ξ h ∧ ξ h < 2 * h ∧ wrv 1 / W (ξ h) ^ 2 = (phi (2 * h) - phi h) / h := by
    intro h hh
    exact Classical.choose_spec (hxi h) hh
  obtain ⟨H, hH⟩ := eventually_atTop.mp hev_abs
  have hevxi : ∀ᶠ h in atTop, |wrv 1| / 4 < |wrv 1 / W (ξ h) ^ 2| := by
    filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0:ℝ)] with h hh hpos
    exact hH (ξ h) (le_trans hh (hξprop h hpos).1.le)
  have heqxi : ∀ᶠ h in atTop, |wrv 1 / W (ξ h) ^ 2| = |phi (2 * h) - phi h| / h := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hpos
    rw [(hξprop h hpos).2.2, abs_div, abs_of_pos hpos]
  have hsmall : ∀ᶠ h in atTop, |phi (2 * h) - phi h| / h < |wrv 1| / 4 :=
    hRHS.eventually (Iio_mem_nhds hqpos)
  have hfalse : ∀ᶠ _h : ℝ in atTop, False := by
    filter_upwards [hevxi, heqxi, hsmall] with h h1 h2 h3
    rw [h2] at h1
    exact (lt_asymm h1) h3
  obtain ⟨h, hc'⟩ := hfalse.exists
  exact hc'

theorem wrv_eq_zero {h : ℝ} (hh : 0 < h) : wrv h = 0 := by
  rw [wrv_const hh (by norm_num : (0:ℝ) < 1)]
  exact wrv_one_zero

theorem phi_eq_one {h : ℝ} (hh : 0 < h) : phi h = 1 := by
  have hder0 : ∀ x : ℝ, 0 < x → HasDerivAt phi 0 x := by
    intro x hx
    simpa [wrv_one_zero] using phi_deriv hx
  have hdiff : DifferentiableOn ℝ phi (Ioi 0) := by
    intro x hx
    exact (hder0 x hx).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv phi) 0 (Ioi 0) := by
    intro x hx
    exact (hder0 x hx).deriv
  have hc : phi h = phi 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero hh (by norm_num)
  have hlim : Tendsto phi atTop (𝓝 1) := phi_tendsto_one
  have hconst_ev : ∀ᶠ t in atTop, phi t = phi 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero ht (by norm_num)
  have hlim2 : Tendsto phi atTop (𝓝 (phi 1)) :=
    (tendsto_const_nhds (x := phi 1)).congr' (hconst_ev.mono fun t ht => ht.symm)
  have h1 : (1:ℝ) = phi 1 := tendsto_nhds_unique hlim hlim2
  rw [hc]
  exact h1.symm

theorem F_eq_Z {h : ℝ} (hh : 0 < h) : F h = Z h := by
  have hVW : VSQ h = W h := by
    have hdiv : VSQ h / W h = 1 := phi_eq_one hh
    have h := (div_eq_iff (W_pos h).ne').mp hdiv
    simpa using h
  have hVsq : VSQ h ^ 2 = F h := VSQ_sq hh
  unfold Z
  rw [← hVsq, hVW]

end Ramanujan1103
