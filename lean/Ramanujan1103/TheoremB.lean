import Ramanujan1103.LogBound
import Ramanujan1103.Modular

noncomputable section
namespace Ramanujan1103
open Real Filter Topology

/-- A bounded error with asymptotically exact doubling tends to zero. -/
theorem bounded_doubling {e : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |e n| ≤ C)
    (hd : Tendsto (fun n => e (n+1) - 2*e n) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hd ⊢
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd (ε/2) (half_pos he))
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have hstep (m : ℕ) (hm : N ≤ m) : 2*|e m| ≤ |e (m+1)|+ε/2 := by
    have ht := hN m hm
    rw [Real.dist_eq,sub_zero] at ht
    have hu := abs_sub_le (2*e m) (e (m+1)) 0
    rw [sub_zero,abs_sub_comm (2*e m),sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
    linarith
  have hlow (j : ℕ) : ε + (j:ℝ)*(ε/2) ≤ |e (n+j)| := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      push_cast
      rw [← Nat.add_assoc]
      linarith [hstep (n+j) (by omega),mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (half_pos he).le]
  obtain ⟨j,hj⟩ := exists_nat_gt (C/(ε/2))
  linarith [(div_lt_iff₀ (half_pos he)).mp hj,hlow j,hb (n+j)]

def err (k : ℝ) := π/2*period k - log (4/k)

theorem err_step {k : ℝ} (ha : 0 < k) (hb : k < 1) :
    err (descend k) - 2*err k = log (4/(1+kc k)^2) := by
  have hc := (kc_range ha hb).1
  unfold err
  rw [period_descend k ha hb,descend_eq ha hb,
    Real.log_div (by norm_num) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (by norm_num) ha.ne',Real.log_div (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  ring

theorem period_asymptotic (k : ℝ) (ha : 0 < k) (hb : k < 1) :
    Tendsto (fun n => period (orbit k n) - (2/π)*Real.log (4/orbit k n)) atTop (𝓝 0) := by
  have p : OrderedPair k (k/2) := ⟨by linarith,by linarith,hb⟩
  have hp (n : ℕ) := (p.iterate n).pos.trans (p.iterate n).lt
  have hq (n : ℕ) := (p.iterate n).top
  have hc : Tendsto (fun n => kc (orbit k n)) atTop (𝓝 1) := by
    simpa [kc] using ((tendsto_const_nhds (x := (1:ℝ))).sub ((orbit_zero ha hb).pow 2)).sqrt
  have hh := ((tendsto_const_nhds (x := (4:ℝ))).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hc).pow 2) (by norm_num)).log (by norm_num)
  norm_num at hh
  have he : Tendsto (fun n => err (orbit k n)) atTop (𝓝 0) := by
    apply bounded_doubling (C := 8+π) (fun n => period_error_bound (hp n) (hq n))
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [orbit_step]
    exact (err_step (hp n) (hq n)).symm
  have ht := he.const_mul (2/π)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold err
  field_simp [Real.pi_ne_zero]


/-- Theorem B. The period is the ratio of the two definite integrals. -/
theorem modular_29 {k l : ℝ} (hl : 0 < l) (hlt : l < k) (hk : k < 1) :
    K (kc l)/K l = 29*(K (kc k)/K k) ↔
      1/(X k l+1)+1/(Y k l+1) = X k l*Y k l/(X k l+Y k l)^2 :=
  modular_iff_of_period_laws period_descend period_asymptotic ⟨hl,hlt,hk⟩

end Ramanujan1103


