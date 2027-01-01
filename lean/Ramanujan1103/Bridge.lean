import Ramanujan1103.Wronskian

noncomputable section
namespace Ramanujan1103
open Real Filter Topology Set

/-- The square of the hypergeometric-integral function. -/
def Z (h : ℝ) := W h ^ 2
/-- Its derivative. -/
def Zd (h : ℝ) := 2 * W h * Wd h

theorem Z_deriv (h : ℝ) : HasDerivAt Z (Zd h) h := by
  convert (W_deriv h).pow 2 using 1
  unfold Zd
  ring

theorem Z_pos (h : ℝ) : 0 < Z h := by
  unfold Z
  exact sq_pos_of_pos (W_pos h)

theorem Z_deriv_zero : HasDerivAt Z (Zd h58) h58 := Z_deriv h58

/-- Differentiation of the inverse period as a function of the height. -/
theorem H_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt H (π / 2 * Z (H s)) s := by
  have hf := R_deriv (H s)
  have hf' : (2 / π / W (H s) ^ 2) ≠ 0 := by
    have hw := (W_pos (H s)).ne'
    positivity
  have hfg : ∀ᶠ y in 𝓝 s, R (H y) = y := by
    filter_upwards [eventually_gt_nhds hs] with y hy
    exact R_H hy
  have h := HasDerivAt.of_local_left_inverse (H_cont hs) hf hf' hfg
  convert h using 1
  unfold Z
  field_simp [Real.pi_ne_zero, (W_pos (H s)).ne']

theorem Rpath_deriv (t : ℝ) : HasDerivAt Rpath (Rpath t) t := by
  unfold Rpath
  simpa using (Real.hasDerivAt_exp t).const_mul (√58)

/-- The derivative of the real path height. -/
def D (t : ℝ) := π / 2 * (Rpath t * Z (G t))

theorem G_deriv (t : ℝ) : HasDerivAt G (D t) t := by
  have h := (H_deriv (Rpath_pos t)).comp t (Rpath_deriv t)
  convert h using 1
  unfold D G
  ring

theorem D_deriv_zero :
    HasDerivAt D (D 0 + π / 2 * √58 * Zd h58 * D 0) 0 := by
  have hz : HasDerivAt (fun t => Z (G t)) (Zd (G 0) * D 0) 0 := by
    simpa [Function.comp_def] using (Z_deriv (G 0)).comp (0 : ℝ) (G_deriv 0)
  have h' := ((Rpath_deriv 0).mul hz).const_mul (π / 2)
  convert h' using 1
  unfold D Rpath
  rw [G_zero, exp_zero, mul_one]
  ring

theorem D_zero_pos : 0 < D 0 := by
  unfold D
  have hp := Real.pi_pos
  have hr := Rpath_pos 0
  have hz := Z_pos (G 0)
  positivity

/-- The value of the coefficient `a` in the master identity, obtained from the
two-point limit and the inverse-function derivative. -/
theorem master_constant :
    (1 / π + √58 * Zd h58 / 2) / Z h58 =
      √58 / √(9801^2 - 1) * (3640 * 1103 / 9801) := by
  have h2 := two_point (D := D) (d := D 0 + π / 2 * √58 * Zd h58 * D 0)
    (fun t => G_deriv t) D_deriv_zero D_zero_pos
  set K : ℝ := 1 + π / 2 * √58 * Zd h58 with hKdef
  have hD : D 0 = π / 2 * √58 * Z h58 := by
    unfold D Rpath
    rw [G_zero, exp_zero, mul_one]
    ring
  have hd : D 0 + π / 2 * √58 * Zd h58 * D 0 = D 0 * K := by
    rw [hKdef]; ring
  rw [hd] at h2
  have hD0 : D 0 ≠ 0 := D_zero_pos.ne'
  have hsin : sinh h58 ≠ 0 := by
    rw [center_sinh]
    positivity
  have hK : sinh h58 * K = 2 * D 0 * (3640 * 1103 / 9801) := by
    have h2' := h2
    field_simp [hD0] at h2'
    nlinarith
  have hZ : Z h58 ≠ 0 := (Z_pos h58).ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hK' : K = 2 * D 0 * (3640 * 1103 / 9801) / sinh h58 := by
    field_simp [hsin] at hK ⊢
    nlinarith
  rw [show (1 / π + √58 * Zd h58 / 2) = K / π by
    rw [hKdef]; field_simp [hπ]]
  rw [hK']
  rw [hD, center_sinh]
  field_simp [hZ, hπ]

end Ramanujan1103
