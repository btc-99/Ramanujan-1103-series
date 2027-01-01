import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Ramanujan1103

/-- The numerator of the modular relation after clearing denominators. -/
def defect (x y : ℝ) := (x+y)^2*(x+y+2) - x*y*(x+1)*(y+1)
def Curve (x y : ℝ) : Prop := defect x y = 0

variable {x y : ℝ}

theorem curve_iff (hx : 0 < x) (hy : 0 < y) :
    Curve x y ↔ 1/(x+1) + 1/(y+1) = x*y/(x+y)^2 := by
  have h₁ : x+1 ≠ 0 := by positivity
  have h₂ : y+1 ≠ 0 := by positivity
  have h₃ : x+y ≠ 0 := by positivity
  unfold Curve defect
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem swap (h : Curve x y) : Curve y x := by
  unfold Curve defect at *
  linarith only [h]

theorem diagonal (hx : 0 < x) (h : Curve x x) : x = 7 := by
  have e : x^2 * (x+1) * (7-x) = 0 := by
    unfold Curve defect at h
    linarith only [h]
  have hp : 0 < x^2 * (x+1) := by positivity
  linarith [(mul_eq_zero.mp e).resolve_left hp.ne']

theorem lower_bound (hx : 0 < x) (hy : 0 < y) (h : Curve x y) : 3 < x := by
  have ha : x*y/(x+y)^2 ≤ 1/4 := by
    have hp : 0 < (x+y)^2 := by positivity
    apply (div_le_iff₀ hp).2
    nlinarith [sq_nonneg (x-y)]
  rw [← (curve_iff hx hy).mp h] at ha
  have hb : 1/(x+1) < 1/4 := by
    linarith [show 0 < 1/(y+1) by positivity]
  have hc := (div_lt_iff₀ (show 0 < x+1 by positivity)).mp hb
  linarith

/-- Polynomial certificate for the first squaring in Section 5. -/
theorem first_square (x y : ℝ) :
    defect x y * defect x (-y) =
    (x^4-y^2)*(y^2-x-2)^2 - 4*y^2*(x+1)*(x^2*y^2-1) := by
  unfold defect
  ring

theorem first_square_iff (hx : 3 < x) (hy : 0 < y) (he : 0 < y^2-x-2) :
    Curve x y ↔ (x^4-y^2)*(y^2-x-2)^2 =
        4*y^2*(x+1)*(x^2*y^2-1) := by
  have hp : 0 < x^2*(y^2-x-2) := by
    have : 0 < x := by linarith
    positivity
  have hq : 0 < y*((y-x-1)^2+x^2+x-1) := by
    apply mul_pos hy
    nlinarith [sq_nonneg (y-x-1)]
  have hn : defect x (-y) < 0 := by
    unfold defect
    linarith only [hp,hq]
  unfold Curve
  rw [← sub_eq_zero (a := (x^4-y^2)*(y^2-x-2)^2), ← first_square, mul_eq_zero, or_iff_left hn.ne]

/-- Difference-of-squares certificate, with a = k*l and b = k'*l'. -/
theorem second_square (x k l a b D s t u : ℝ)
    (hs : s^2 = x+1) (ht : t^2 = a) (hu : u^2 = 2*b*D)
    (ha : k*l = a) (hd : (k-l)^2 = D*(D+2*b)) :
    (x*(k+l)-2*s*(k-l))^2 - (2*x*t+(x+2)*u)^2 =
    (x+2)^2*D^2 - 4*x*s*(k^2-l^2) - 4*x*(x+2)*t*u := by
  linear_combination 4*(k-l)^2*hs - 4*x^2*ht - (x+2)^2*hu +
    4*x^2*ha + (x+2)^2*hd

/-- Exact form before dividing by (x-y)^2, valid even on the diagonal. -/
theorem local_cross (h : Curve x y) :
    (x*y-49)*(x+y+2)*(x*y) =
    (x-y)^2*(3*x*y+(x+y+14)*(x+y+2)) := by
  unfold Curve defect at h
  linear_combination -(x+y+14)*h

theorem local_identity (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (h : Curve x y) :
    (x*y-49)/(x-y)^2 = 3/(x+y+2)+(x+y+14)/(x*y) := by
  have hd := sub_ne_zero.mpr hne
  have hs : x+y+2 ≠ 0 := by positivity
  have hx' := hx.ne'
  have hy' := hy.ne'
  field_simp
  linarith only [local_cross h]

end Ramanujan1103


