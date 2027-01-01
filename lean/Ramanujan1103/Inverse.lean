import Ramanujan1103.TheoremB
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Ramanujan1103
open Real Set Filter Topology

theorem K_cont : ContinuousOn K (Ioo 0 1) := by
  rw [continuousOn_iff_continuous_restrict]
  let f : Ioo (0:ℝ) 1 → ℝ → ℝ := fun k => integrand k
  have hf : Continuous f.uncurry := by
    unfold Function.uncurry f integrand
    apply Continuous.div continuous_const (by fun_prop)
    intro p
    exact (Real.sqrt_pos.2 (rad_pos p.1.property.1 p.1.property.2 p.2)).ne'
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 (π/2)

theorem period_cont : ContinuousOn period (Ioo 0 1) := by
  have hc : Continuous kc := by unfold kc; fun_prop
  exact (K_cont.comp hc.continuousOn (fun x hx => kc_range hx.1 hx.2)).div K_cont
    (fun x hx => (K_pos hx.1 hx.2).ne')

theorem period_pos {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : 0 < period k :=
  div_pos (K_pos (kc_range hk.1 hk.2).1 (kc_range hk.1 hk.2).2) (K_pos hk.1 hk.2)

theorem period_order {k l : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hl : l ∈ Ioo (0:ℝ) 1) :
    period k < period l ↔ l < k := by
  refine ⟨fun h => ?_,fun h => OrderedPair.period_lt ⟨hl.1,h,hk.2⟩⟩
  rcases lt_trichotomy k l with ht|ht|ht
  · exact False.elim (h.not_ge (OrderedPair.period_lt ⟨hk.1,ht,hl.2⟩).le)
  · exact False.elim (h.ne (congrArg period ht))
  · exact ht

theorem period_surj (r : ℝ) (hr : 0 < r) : ∃ k ∈ Ioo (0:ℝ) 1, period k = r := by
  have p : OrderedPair (1/2) (1/4) := ⟨by norm_num,by norm_num,by norm_num⟩
  have hp (n : ℕ) : orbit (1/2) n ∈ Ioo (0:ℝ) 1 :=
    ⟨(p.iterate n).pos.trans (p.iterate n).lt,(p.iterate n).top⟩
  have h (n : ℕ) : (n+1:ℝ)*period (1/2) ≤ period (orbit (1/2) n) := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [orbit_step,period_descend _ (hp n).1 (hp n).2]
      push_cast
      have he : 0 < period (1/2) := period_pos (hp 0)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le]
  have he : 0 < period (1/2) := period_pos (hp 0)
  obtain ⟨n,hn⟩ := exists_nat_gt (max r (1/r)/period (1/2))
  have ht : max r (1/r) < period (orbit (1/2) n) := by
    linarith [(div_lt_iff₀ he).mp hn,h n]
  obtain ⟨hu,hv⟩ := max_lt_iff.mp ht
  have hc := kc_range (hp n).1 (hp n).2
  have hl : period (kc (orbit (1/2) n)) < r := by
    have e : period (kc (orbit (1/2) n)) = 1/period (orbit (1/2) n) := by
      unfold period
      rw [kc_kc (hp n).1 (hp n).2,one_div (K (kc (orbit (1/2) n))/K (orbit (1/2) n)),inv_div]
    rw [e,div_lt_iff₀ (period_pos (hp n)),mul_comm]
    exact (div_lt_iff₀ hr).mp hv
  have ha := (period_order hc (hp n)).mp (hl.trans hu)
  have hm : Icc (orbit (1/2) n) (kc (orbit (1/2) n)) ⊆ Ioo (0:ℝ) 1 :=
    fun _ hx => ⟨(hp n).1.trans_le hx.1,hx.2.trans_lt hc.2⟩
  obtain ⟨k,hk,e⟩ := intermediate_value_Icc' ha.le (period_cont.mono hm) ⟨hl.le,hu.le⟩
  exact ⟨k,hm hk,e⟩

def modulus (r : ℝ) := if h : 0 < r then Classical.choose (period_surj r h) else 0

theorem modulus_spec {r : ℝ} (hr : 0 < r) :
    modulus r ∈ Ioo (0:ℝ) 1 ∧ period (modulus r) = r := by
  rw [modulus,dif_pos hr]
  exact Classical.choose_spec (period_surj r hr)

theorem modulus_cont {r : ℝ} (hr : 0 < r) : ContinuousAt modulus r := by
  have hm := modulus_spec hr
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hm.1.1)
    have hx : b ∈ Ioo (0:ℝ) 1 := ⟨(max_lt_iff.mp hb).2,hb'.trans hm.1.2⟩
    have ht := (period_order hm.1 hx).mpr hb'
    rw [hm.2] at ht
    filter_upwards [lt_mem_nhds hr,gt_mem_nhds ht] with s hs he
    exact (max_lt_iff.mp hb).1.trans ((period_order (modulus_spec hs).1 hx).mp
      (by rwa [(modulus_spec hs).2]))
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha hm.1.2)
    have hx : b ∈ Ioo (0:ℝ) 1 := ⟨hm.1.1.trans hb,(lt_min_iff.mp hb').2⟩
    have ht := (period_order hx hm.1).mpr hb
    rw [hm.2] at ht
    filter_upwards [lt_mem_nhds hr,lt_mem_nhds ht] with s hs he
    exact ((period_order hx (modulus_spec hs).1).mp
      (by rwa [(modulus_spec hs).2])).trans (lt_min_iff.mp hb').1

end Ramanujan1103


