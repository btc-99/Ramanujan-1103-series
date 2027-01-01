import Ramanujan1103.Curve

noncomputable section
namespace Ramanujan1103
open Filter Topology

/-- u is the positive cube root of k'l'/(2√(kl)).
    Using u avoids real fractional powers throughout the local calculation. -/
def Quartic (x y u : ℝ) : Prop := u^2*(y^4-x^2) = x^4-y^2
def product (x y u : ℝ) := (1+2*x^2/u^2)*(1+2*y^2*u^2)
def scale (x y : ℝ) := (x-y)/112
def slope (x y : ℝ) := 112*(x+y)*(x^2+y^2+1)/(y^4-x^2)
def curvature (x y : ℝ) := 3/(x+y+2)+(x+y+14)/(x*y)
def speed (x y u : ℝ) := slope x y * (u^2+u+1)/(u+1)
def regular (x y u : ℝ) :=
  (2*112^2*curvature x y*(1+2*x*y+99) +
    2/u^2*(112-y*slope x y)^2) / (speed x y u)^2

variable {x y u : ℝ}

theorem center (hx : 0 < x) (hu : 0 < u) (h : Curve x x)
    (hq : Quartic x x u) : x = 7 ∧ u = 1 ∧ product x x u = 9801 := by
  have he := diagonal hx h
  subst x
  unfold Quartic at hq
  have eu : u = 1 := by nlinarith [hq]
  subst u
  norm_num [product]

theorem slope_eq (hq : Quartic x y u) (hn : y^4-x^2 ≠ 0) :
    u^2-1 = scale x y * slope x y := by
  unfold Quartic at hq
  unfold scale slope
  field_simp
  linarith only [hq]

theorem speed_eq (hu : 0 < u) (hq : Quartic x y u) (hn : y^4-x^2 ≠ 0) :
    u^3-1 = scale x y * speed x y u := by
  have hp : u+1 ≠ 0 := by positivity
  unfold speed
  rw [← mul_div_assoc, ← mul_assoc, ← slope_eq hq hn]
  field_simp
  ring

theorem complete_square (x y : ℝ) (hu : 0 < u) :
    product x y u - 99^2 =
    2*(x*y-49)*(1+2*x*y+99) + 2/u^2*(x-y*u^2)^2 := by
  have hu' := hu.ne'
  unfold product
  field_simp
  ring

theorem regular_eq (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hne : x ≠ y) (h : Curve x y) (hq : Quartic x y u) (hn : y^4-x^2 ≠ 0) :
    (product x y u - 99^2)/(u^3-1)^2 = regular x y u := by
  have hd : scale x y ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  have he : x*y-49 = scale x y ^ 2 * (112^2 * curvature x y) := by
    unfold scale curvature
    rw [← local_identity hx hy hne h]
    have ha := sub_ne_zero.mpr hne
    field_simp

  have hf : x-y*u^2 = scale x y * (112-y*slope x y) := by
    have ha : x-y = 112 * scale x y := by unfold scale; ring
    linear_combination ha - y * slope_eq hq hn
  rw [complete_square x y hu, he, hf, speed_eq hu hq hn, mul_pow]
  unfold regular
  have hc := mul_div_mul_left
    (2*112^2*curvature x y*(1+2*x*y+99) + 2/u^2*(112-y*slope x y)^2)
    (speed x y u ^ 2) (pow_ne_zero 2 hd)
  refine Eq.trans ?_ hc
  congr 1 <;> ring

theorem center_values :
    curvature 7 7 = 85/112 ∧ slope 7 7 = 66 ∧ speed 7 7 1 = 99 ∧
    regular 7 7 1 = 3640*1103/9801 := by
  norm_num [regular, speed, slope, curvature]

/-- No differentiability or nonzero velocity assumption on the path. -/
theorem local_limit {ι : Type*} {L : Filter ι} {X Y U : ι → ℝ}
    (hx : Tendsto X L (𝓝 7)) (hy : Tendsto Y L (𝓝 7)) (hu : Tendsto U L (𝓝 1))
    (h : ∀ᶠ i in L, X i ≠ Y i ∧ Curve (X i) (Y i) ∧ Quartic (X i) (Y i) (U i)) :
    Tendsto (fun i => (product (X i) (Y i) (U i) - 99^2)/(U i^3-1)^2)
      L (𝓝 (3640*1103/9801)) := by
  have hs : Tendsto (fun i => slope (X i) (Y i)) L (𝓝 (slope 7 7)) := by
    unfold slope
    exact ((tendsto_const_nhds.mul (hx.add hy)).mul
      (((hx.pow 2).add (hy.pow 2)).add tendsto_const_nhds)).div
      ((hy.pow 4).sub (hx.pow 2)) (by norm_num)
  have hc : Tendsto (fun i => curvature (X i) (Y i)) L (𝓝 (curvature 7 7)) := by
    unfold curvature
    exact (tendsto_const_nhds.div ((hx.add hy).add tendsto_const_nhds) (by norm_num)).add
      (((hx.add hy).add tendsto_const_nhds).div (hx.mul hy) (by norm_num))
  have hv : Tendsto (fun i => speed (X i) (Y i) (U i)) L (𝓝 (speed 7 7 1)) := by
    unfold speed
    exact (hs.mul (((hu.pow 2).add hu).add tendsto_const_nhds)).div
      (hu.add tendsto_const_nhds) (by norm_num)
  have hr : Tendsto (fun i => regular (X i) (Y i) (U i)) L (𝓝 (regular 7 7 1)) := by
    unfold regular
    exact (((tendsto_const_nhds.mul hc).mul
      ((tendsto_const_nhds.add ((tendsto_const_nhds.mul hx).mul hy)).add
        tendsto_const_nhds)).add
      ((tendsto_const_nhds.div (hu.pow 2) (by norm_num)).mul
        ((tendsto_const_nhds.sub (hy.mul hs)).pow 2))).div (hv.pow 2)
          (by norm_num [speed, slope])
  rw [center_values.2.2.2] at hr
  refine hr.congr' ?_
  have hn := ((hy.pow 4).sub (hx.pow 2)).eventually
    (Ioi_mem_nhds (show (0:ℝ) < 7^4-7^2 by norm_num))
  filter_upwards [h, hx.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 7)),
    hy.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 7)),
    hu.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)), hn] with i hi hxi hyi hui hni
  exact (regular_eq hxi hyi hui hi.1 hi.2.1 hi.2.2 (ne_of_gt hni)).symm

end Ramanujan1103

