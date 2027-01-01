import Ramanujan1103.Moduli

noncomputable section
namespace Ramanujan1103
open Real Set

def integrand (k θ : ℝ) := 1 / Real.sqrt (1-k^2 * Real.sin θ ^ 2)

variable {k l : ℝ}

theorem rad_pos (ha : 0 < k) (hb : k < 1) (θ : ℝ) :
    0 < 1-k^2 * Real.sin θ ^ 2 := by
  have h : sin θ ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq θ]
  nlinarith [mul_le_of_le_one_right (sq_nonneg k) h]

theorem integrand_cont (ha : 0 < k) (hb : k < 1) : Continuous (integrand k) := by
  unfold integrand
  exact continuous_const.div (by fun_prop) (fun θ => (Real.sqrt_pos.2 (rad_pos ha hb θ)).ne')

theorem K_pos (ha : 0 < k) (hb : k < 1) : 0 < K k := by
  have hp (θ : ℝ) : 0 < integrand k θ :=
    one_div_pos.mpr (Real.sqrt_pos.2 (rad_pos ha hb θ))
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos (continuousOn_const (c := (0:ℝ))) (integrand_cont ha hb).continuousOn
      (fun θ _ => (hp θ).le) ⟨0,left_mem_Icc.mpr pi_div_two_pos.le,hp 0⟩
  simpa [K,integrand] using h

theorem OrderedPair.K_lt (p : OrderedPair k l) : K l < K k := by
  have ha := p.pos.trans p.lt
  have hb := p.lt.trans p.top
  have hlt : l^2 < k^2 := by nlinarith [p.pos,p.lt]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos (integrand_cont p.pos hb).continuousOn (integrand_cont ha p.top).continuousOn
  · intro θ _
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (rad_pos ha p.top θ))
      (Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)) _))
  · refine ⟨π/2,right_mem_Icc.mpr pi_div_two_pos.le,?_⟩
    apply one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (rad_pos ha p.top _))
    apply Real.sqrt_lt_sqrt (rad_pos ha p.top _).le
    simpa [Real.sin_pi_div_two] using hlt

theorem OrderedPair.period_lt (p : OrderedPair k l) : period k < period l := by
  unfold period
  rw [div_lt_div_iff₀ (K_pos (p.pos.trans p.lt) p.top) (K_pos p.pos (p.lt.trans p.top))]
  exact mul_lt_mul p.compl.K_lt p.K_lt.le (K_pos p.pos (p.lt.trans p.top))
    (K_pos (p.compl.pos.trans p.compl.lt) p.compl.top).le

theorem period_inj : InjOn period (Ioo 0 1) := by
  intro a ha b hb e
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((OrderedPair.period_lt ⟨ha.1,h,hb.2⟩).ne e.symm)
  · exact h
  · exact False.elim ((OrderedPair.period_lt ⟨hb.1,h,ha.2⟩).ne e)

end Ramanujan1103
