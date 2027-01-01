import Ramanujan1103.Height
import Mathlib.Analysis.Calculus.LHopital

noncomputable section
namespace Ramanujan1103
open Real Filter Topology

theorem quadratic_ratio {f g df dg : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hd : df 0 = 0) (he : dg 0 = 0)
    (ha : HasDerivAt df a 0) (hb : HasDerivAt dg b 0) (hn : b ≠ 0) :
    Tendsto (fun t => f t/g t) (𝓝[≠] 0) (𝓝 (a/b)) := by
  have hu := ha.tendsto_slope_zero
  have hv := hb.tendsto_slope_zero
  simp only [zero_add,hd,he,sub_zero,smul_eq_mul] at hu hv
  have hf' := (hf 0).continuousAt
  have hg' := (hg 0).continuousAt
  unfold ContinuousAt at hf' hg'
  rw [hf0] at hf'
  rw [hg0] at hg'
  apply HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf) (Eventually.of_forall hg)
    _ (hf'.mono_left nhdsWithin_le_nhds) (hg'.mono_left nhdsWithin_le_nhds)
  · refine (hu.div hv hn).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_div_mul_left _ _ (inv_ne_zero (show t ≠ 0 from ht))
  · filter_upwards [hv.eventually_ne hn] with t ht
    exact right_ne_zero_of_mul ht

def Rpath (t : ℝ) := √58 * exp t
def G (t : ℝ) := H (Rpath t)

theorem G_zero : G 0 = h58 := by simp [G,Rpath,h58]
theorem Rpath_pos (t : ℝ) : 0 < Rpath t := by unfold Rpath; positivity

theorem G_limit :
    Tendsto (fun t => (cosh ((G t+G (-t))/2)-cosh h58) /
      (exp ((G t-G (-t))/2)-1)^2) (𝓝[≠] 0) (𝓝 (3640*1103/9801)) := by
  have ht : Tendsto Rpath (𝓝[≠] 0) (𝓝[≠] (√58)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous Rpath := by unfold Rpath; fun_prop
      simpa [Rpath] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change √58*exp t ≠ √58
      intro h
      have he : exp t = exp 0 := by
        apply mul_left_cancel₀ (show √58 ≠ 0 by positivity)
        simpa using h
      exact ht (Real.exp_injective he)
  refine (symmetric_limit.comp ht).congr' (Eventually.of_forall fun t => ?_)
  have he : 58/Rpath t = Rpath (-t) := by
    unfold Rpath
    rw [exp_neg,div_eq_iff (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 58)]
  simp only [Function.comp_apply,he,G]

/-- Two moving moduli, parametrized by the displacement of log r. -/
theorem two_point {D : ℝ → ℝ} {d : ℝ}
    (hd : ∀ t, HasDerivAt G (D t) t) (he : HasDerivAt D d 0) (hp : 0 < D 0) :
    sinh h58 * d / (2 * D 0^2) = 3640*1103/9801 := by
  let A := fun t => (G t + G (-t))/2
  let B := fun t => (G t - G (-t))/2
  let u := fun t => (D t - D (-t))/2
  let v := fun t => (D t + D (-t))/2
  have hA (t : ℝ) : HasDerivAt A (u t) t := by
    simpa [A,u,Function.comp_def,sub_eq_add_neg] using
      ((hd t).add ((hd (-t)).comp t (hasDerivAt_id' t).neg)).div_const 2
  have hB (t : ℝ) : HasDerivAt B (v t) t := by
    simpa [B,v,Function.comp_def] using
      ((hd t).sub ((hd (-t)).comp t (hasDerivAt_id' t).neg)).div_const 2
  have ha : A 0 = h58 := by simp [A,G_zero,add_self_div_two]
  have hb : B 0 = 0 := by simp [B]
  have hu : u 0 = 0 := by simp [u]
  have hv : v 0 = D 0 := by simp [v,add_self_div_two]
  have hm : HasDerivAt (fun t => D (-t)) (-d) 0 := by
    have hh : HasDerivAt D d (-0) := by simpa
    simpa [Function.comp_def] using hh.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hdu : HasDerivAt u d 0 := by
    simpa [u,add_self_div_two] using (he.sub hm).div_const 2
  have hdv : HasDerivAt v 0 0 := by
    simpa [v] using (he.add hm).div_const 2
  apply tendsto_nhds_unique _ G_limit
  apply quadratic_ratio (df := fun t => sinh (A t)*u t)
    (dg := fun t => 2*(exp (B t)-1)*(exp (B t)*v t))
  · intro t
    exact (hA t).cosh.sub_const _
  · intro t
    simpa [B] using (((hB t).exp.sub_const 1).pow 2)
  · change cosh (A 0)-cosh h58 = 0
    simp [ha]
  · change (exp (B 0)-1)^2 = 0
    simp [hb]
  · simp [hu]
  · simp [hb]
  · simpa [ha,hu] using (hA 0).sinh.mul hdu
  · convert (((hB 0).exp.sub_const 1).const_mul 2).mul ((hB 0).exp.mul hdv) using 1
    simp [hb,hv]
    ring
  · positivity

end Ramanujan1103

