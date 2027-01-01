import Ramanujan1103.Series

noncomputable section
namespace Ramanujan1103
open Filter Topology

/-- Section 6 with the hypotheses from earlier sections stated explicitly.
    The limit in the last premise is the derivative formula of Section 3,
    written WITHOUT dividing by the unknown local limit. -/
theorem reduce_at_center {ι : Type*} {L : Filter ι} [L.NeBot]
    {X Y U : ι → ℝ} {x u a z : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hc : Curve x x) (hq : Quartic x x u)
    (hz : z = 1/(product x x u)^2)
    (tx : Tendsto X L (𝓝 x)) (ty : Tendsto Y L (𝓝 x)) (tu : Tendsto U L (𝓝 u))
    (hp : ∀ᶠ i in L, X i ≠ Y i ∧ Curve (X i) (Y i) ∧ Quartic (X i) (Y i) (U i))
    (hm : Master z a (Real.sqrt 58))
    (hd : Tendsto (fun i => Real.sqrt 58 / Real.sqrt ((product x x u)^2-1) *
       ((product (X i) (Y i) (U i) - product x x u)/(U i^3-1)^2)) L (𝓝 a)) :
    Target := by
  obtain ⟨ex, eu, ep⟩ := center hx hu hc hq
  rw [ep] at hz hd
  rw [hz] at hm
  rw [ex] at tx ty
  rw [eu] at tu
  have hl := local_limit tx ty tu hp
  have hf := hl.const_mul (Real.sqrt 58 / Real.sqrt (9801^2-1))
  rw [show (99:ℝ)^2 = 9801 by norm_num] at hf
  exact of_master hm (tendsto_nhds_unique hd hf)

/-- Arithmetic core of the degree test. A doubled error tending to zero
must have been zero initially. -/
theorem doubling_zero (e : ℕ → ℝ) (step : ∀ n, e (n+1) = 2*e n)
    (lim : Tendsto e atTop (𝓝 0)) : e 0 = 0 := by
  have bound (n : ℕ) : |e 0| ≤ |e n| := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [step, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_nonneg (e n)]
  have h := ge_of_tendsto lim.abs (Eventually.of_forall bound)
  rw [abs_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The log asymptotic is needed only through the three errors below.
    K,L are the descending moduli, R,S their respective period ratios. -/
theorem degree_from_logs (K L R S : ℕ → ℝ)
    (hr : ∀ n, R (n+1) = 2*R n) (hs : ∀ n, S (n+1) = 2*S n)
    (hk : Tendsto (fun n => R n - (2/Real.pi)*Real.log (4/K n)) atTop (𝓝 0))
    (hl : Tendsto (fun n => S n - (2/Real.pi)*Real.log (4/L n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => Real.log (4/L n) - 29*Real.log (4/K n)) atTop (𝓝 0)) :
    S 0 = 29*R 0 := by
  apply sub_eq_zero.mp
  apply doubling_zero (fun n => S n - 29*R n)
  · intro n
    rw [hs, hr]
    ring
  · have ht := (hl.sub (hk.const_mul 29)).add (hd.const_mul (2/Real.pi))
    simp only [mul_zero, sub_zero, add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    ring

end Ramanujan1103

