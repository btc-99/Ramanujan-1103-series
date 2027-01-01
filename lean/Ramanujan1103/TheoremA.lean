import Ramanujan1103.Clausen

noncomputable section
namespace Ramanujan1103
open Real Filter Topology

/-- The constant coefficient in the master identity, in terms of the
integral at the center. -/
def masterA : ℝ := (1 / π + √58 * Zd h58 / 2) / Z h58

theorem masterA_spec :
    masterA = √58 / √(9801^2 - 1) * (3640 * 1103 / 9801) :=
  master_constant

theorem zed_h58_eq : zed h58 = 1 / 9801^2 := by
  rw [zed_cosh, center_cosh]

theorem velocity_h58_sqrt : vel h58 = √(1 - zed h58) := by
  have hpos := vel_pos center_positive
  have hvsq := vel_sq h58
  rw [← hvsq, Real.sqrt_sq hpos.le]

/-- The derivative of the square series at the center agrees with the
derivative of `W ^ 2`, because the two functions agree on a neighbourhood. -/
theorem derivative_match : F1 h58 = Zd h58 := by
  have hev : F =ᶠ[𝓝 h58] Z := by
    filter_upwards [Ioi_mem_nhds center_positive] with y hy
    exact F_eq_Z hy
  have hFd := F_hasDerivAt h58 center_positive
  have hZd : HasDerivAt F (Zd h58) h58 :=
    (Z_deriv h58).congr_of_eventuallyEq hev
  exact hFd.unique hZd

theorem hasSum_coeff_Z :
    HasSum (fun n : ℕ => coeff n * (zed h58 / 256) ^ n) (Z h58) := by
  have hsum : HasSum (fun n : ℕ => c n * zed h58 ^ n) (Z h58) := by
    rw [← F_eq_Z center_positive]
    exact (summable_F_term center_positive).hasSum
  refine hsum.congr_fun (fun n => ?_)
  unfold c coeff
  rw [div_pow]
  ring

theorem hasSum_weighted :
    HasSum (fun n : ℕ => (n : ℝ) * coeff n * (zed h58 / 256) ^ n)
      (-F1 h58 / (2 * vel h58)) := by
  have hvne : vel h58 ≠ 0 := (vel_pos center_positive).ne'
  have hsumF1 : HasSum (fun n : ℕ =>
      -(c n * (2 * (n : ℝ)) * (zed h58 ^ n * vel h58))) (F1 h58) := by
    unfold F1
    apply Summable.hasSum
    refine (summable_F1_term center_positive).congr (fun n => ?_)
    ring
  have h := hsumF1.mul_left (-(1 / (2 * vel h58)))
  have hsum_val : (-(1 / (2 * vel h58))) * F1 h58 =
      -F1 h58 / (2 * vel h58) := by ring
  rw [hsum_val] at h
  refine h.congr_fun (fun n => ?_)
  unfold c coeff
  rw [div_pow]
  field_simp [hvne, show (256:ℝ) ^ n ≠ 0 by positivity]

theorem master_at_center :
    Master (zed h58) masterA (√58) := by
  unfold Master
  have hsumZ := hasSum_coeff_Z
  have hsumN := hasSum_weighted
  have hv_sqrt : √(1 - zed h58) = vel h58 := velocity_h58_sqrt.symm
  have hA := hsumZ.mul_left masterA
  have hB := hsumN.mul_left (√58 * √(1 - zed h58))
  have hsum := hA.add hB
  have hsum_eq : masterA * Z h58 +
      (√58 * √(1 - zed h58)) * (-F1 h58 / (2 * vel h58)) = 1 / π := by
    rw [hv_sqrt, derivative_match]
    unfold masterA
    have hZne : Z h58 ≠ 0 := (Z_pos h58).ne'
    have hvne : vel h58 ≠ 0 := (vel_pos center_positive).ne'
    field_simp [hZne, hvne]
    ring
  have hfun : (fun n : ℕ =>
      masterA * (coeff n * (zed h58 / 256) ^ n) +
        (√58 * √(1 - zed h58)) * ((n : ℝ) * coeff n * (zed h58 / 256) ^ n))
      = fun n : ℕ =>
        coeff n * (zed h58 / 256) ^ n *
          (masterA + √58 * √(1 - zed h58) * (n : ℝ)) := by
    funext n
    ring
  rw [hfun, hsum_eq] at hsum
  exact hsum

theorem master_final : Master (1 / 9801^2) masterA (√58) := by
  rw [← zed_h58_eq]
  exact master_at_center

/-- Ramanujan's 1103 series for `1 / π`, unconditionally. -/
theorem ramanujan_1103 : Target :=
  of_master master_final masterA_spec

end Ramanujan1103
