import Ramanujan1103.Complement

noncomputable section
namespace Ramanujan1103
open Filter Topology

variable {k l : ℝ}

theorem T_T (hk : 0 < k) : T (T k) = k := by
  have ht : 1 + (1-k)/(1+k) ≠ 0 := by
    intro h
    field_simp at h
    linarith
  unfold T
  field_simp
  ring

theorem kc_T_sq (ha : 0 < k) (hb : k < 1) :
    kc (T k)^2 = 4*k/(1+k)^2 := by
  have h : 0 < T k := div_pos (by linarith) (by positivity)
  have h' : T k < 1 := by
    unfold T
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [kc_sq h h']
  unfold T
  field_simp
  ring

namespace OrderedPair
variable (p : OrderedPair k l)
include p

theorem tref : geom (T l) (T k) = bprod k l / ((1+k)*(1+l)) := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have hb := p.bpos
  apply (pow_left_inj₀ p.reflect.tpos.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [p.reflect.tsq,div_pow]
  unfold bprod T
  rw [mul_pow,kc_sq hk p.top,kc_sq hl (p.lt.trans p.top)]
  field_simp
  ring

theorem bref : bprod (T l) (T k) = 4*geom k l / ((1+k)*(1+l)) := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.tpos
  apply (pow_left_inj₀ p.reflect.bpos.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  unfold bprod
  rw [mul_pow,kc_T_sq hl (p.lt.trans p.top),kc_T_sq hk p.top,div_pow,mul_pow,p.tsq]
  field_simp


theorem uref : U (T l) (T k) = (U k l)⁻¹ := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.tpos
  have hb := p.bpos
  apply (pow_left_inj₀ p.reflect.upos.le (inv_pos.mpr p.upos).le (by decide : (3:ℕ) ≠ 0)).mp
  rw [p.reflect.cube,inv_pow,p.cube,p.tref,p.bref]
  field_simp
  ring

theorem xref : X (T l) (T k) = Y k l := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.tpos
  have hu := p.upos
  have h : gap (T l) (T k) = 2*delta k l / ((1+k)*(1+l)) := by
    unfold gap delta
    rw [p.bref]
    unfold T
    field_simp
    ring
  rw [p.reflect.geq,p.tref,p.uref,p.beq,p.deq] at h
  field_simp at h
  apply (pow_left_inj₀ p.reflect.xpos.le p.ypos.le (by decide : (2:ℕ) ≠ 0)).mp
  linarith only [h]

theorem yref : Y (T l) (T k) = X k l := by
  have h := p.reflect.xref
  rw [T_T p.pos,T_T (p.pos.trans p.lt)] at h
  exact h.symm

theorem descent_curve (h : Curve (X k l) (Y k l)) :
    Curve (X (T (kc k)) (T (kc l))) (Y (T (kc k)) (T (kc l))) := by
  rw [p.compl.xref,p.compl.yref]
  exact swap (p.complement_curve h)
end OrderedPair

def descend (k : ℝ) := T (kc k)
def orbit (k : ℝ) (n : ℕ) := descend^[n] k

theorem orbit_step (k : ℝ) (n : ℕ) : orbit k (n+1) = descend (orbit k n) :=
  Function.iterate_succ_apply' _ _ _

theorem descent_lt (ha : 0 < k) (hb : k < 1) : descend k < k^2 := by
  have h := (kc_range ha hb).1
  unfold descend T
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [kc_sq ha hb,mul_pos (sq_pos_of_pos ha) h]

theorem OrderedPair.iterate (p : OrderedPair k l) (n : ℕ) :
    OrderedPair (orbit k n) (orbit l n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [orbit_step,orbit_step]
    exact ih.compl.reflect

theorem OrderedPair.persist (p : OrderedPair k l) (h : Curve (X k l) (Y k l)) (n : ℕ) :
    Curve (X (orbit k n) (orbit l n)) (Y (orbit k n) (orbit l n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [orbit_step,orbit_step]
    exact (p.iterate n).descent_curve ih

theorem orbit_zero (ha : 0 < k) (hb : k < 1) : Tendsto (orbit k) atTop (𝓝 0) := by
  have p : OrderedPair k (k/2) := ⟨by linarith,by linarith,hb⟩
  have hp (n : ℕ) := (p.iterate n).pos.trans (p.iterate n).lt
  have bound (n : ℕ) : orbit k n ≤ k^n := by
    induction n with
    | zero => simpa [orbit] using hb.le
    | succ n ih =>
      rw [orbit_step,pow_succ]
      have ht : orbit k n ≤ k := by
        cases n with
        | zero => exact le_rfl
        | succ m =>
          exact ih.trans (by rw [pow_succ]; exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le hb.le))
      exact (descent_lt (hp n) (p.iterate n).top).le.trans
        (by rw [sq]; exact mul_le_mul ih ht (hp n).le (pow_nonneg ha.le _))
  exact squeeze_zero (fun n => (hp n).le) bound (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hb)

end Ramanujan1103

