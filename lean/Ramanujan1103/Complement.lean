import Ramanujan1103.Moduli

noncomputable section
namespace Ramanujan1103

theorem quartic_bounds {x y u : ℝ} (hx : 3 < x) (hu : 0 < u)
    (hq : Quartic x y u) : x < y^2 ∧ y^2 < x^4 := by
  unfold Quartic at hq
  have ht : x < x^4 := by nlinarith [sq_nonneg (x^2-2)]
  have hy : x < y^2 := by
    by_contra! h
    have he : y^4-x^2 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y^2 by nlinarith)]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) he]
  have he : 0 < y^4-x^2 := by nlinarith [mul_pos (sub_pos.mpr hy) (show 0 < x+y^2 by nlinarith)]
  exact ⟨hy, by linarith [mul_pos (sq_pos_of_pos hu) he]⟩

private theorem reversible {x y u v d s : ℝ} (hx : 3 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hs : 0 < s) (hsq : s^2 = x+1)
    (hq : Quartic x y u) (hdv : d^2*u^2 = v^2*(u^2+x^2)) :
    Curve x y ↔ (y^2-x-2)*v = 2*s*d := by
  obtain ⟨h₁,h₂⟩ := quartic_bounds hx hu hq
  have aux : (x^4-y^2)*d^2 = v^2*y^2*(x^2*y^2-1) := by
    unfold Quartic at hq
    rw [← hq]
    linear_combination (y^4-x^2)*hdv + v^2*hq
  have he : Curve x y ↔ (y^2-x-2)^2*v^2 = 4*(x+1)*d^2 := by
    have hm : x^4-y^2 ≠ 0 := (sub_pos.mpr h₂).ne'
    have equiv : ((x^4-y^2)*(y^2-x-2)^2 = 4*y^2*(x+1)*(x^2*y^2-1)) ↔
        (y^2-x-2)^2*v^2 = 4*(x+1)*d^2 := by
      rw [← mul_right_cancel_iff_of_pos (sq_pos_of_pos hv),
        show (y^2-x-2)^2*v^2 = 4*(x+1)*d^2 ↔ _ from (mul_left_cancel_iff_of_pos (sub_pos.mpr h₂)).symm]
      have eq := congrArg (fun z : ℝ => 4*(x+1)*z) aux
      dsimp at eq
      constructor <;> intro h <;> linarith only [h,eq]
    constructor
    · intro h
      apply equiv.mp
      rw [← sub_eq_zero, ← first_square, show defect x y = 0 from h, zero_mul]
    · intro h
      have hlt : v^2 < d^2 := by
        apply lt_of_mul_lt_mul_right _ (sq_nonneg u)
        rw [hdv]
        nlinarith [mul_pos (sq_pos_of_pos hv) (show 0 < x^2 by nlinarith)]
      have hp : 0 < y^2-x-2 := by
        by_contra! hn
        have hle : (y^2-x-2)^2 ≤ 4 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg v),
          mul_pos (show 0 < x by linarith) (sq_pos_of_pos hd)]
      exact (first_square_iff hx hy hp).mpr (equiv.mpr h)
  rw [he]
  have hdv' : v < d := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right (show d^2 ≤ v^2 by nlinarith) (sq_nonneg u),
      mul_pos (sq_pos_of_pos hv) (show 0 < x^2 by nlinarith)]
  have hp : 0 < (y^2-x-2)*v + 2*s*d := by
    have : 1 < s := by nlinarith
    nlinarith
  rw [show 4*(x+1)*d^2 = (2*s*d)^2 by rw [mul_pow,mul_pow,hsq]; ring,
      ← mul_pow, ← sub_eq_zero, sq_sub_sq, mul_eq_zero]
  simp [hp.ne', sub_eq_zero]

def Invariant (k l x : ℝ) :=
  (x+2)^2*gap k l^2 - 4*x*Real.sqrt (x+1)*(k^2-l^2) -
    4*x*(x+2)*(geom k l*V k l) = 0

namespace OrderedPair
variable {k l : ℝ} (p : OrderedPair k l)
include p

theorem root (hx : 3 < X k l) :
    Curve (X k l) (Y k l) ↔
    X k l*(k+l)-2*Real.sqrt (X k l+1)*(k-l) =
    2*X k l*geom k l+(X k l+2)*V k l := by
  have ha : (k-l)^2*U k l^2 = V k l^2*(U k l^2+X k l^2) := by
    rw [p.diff,p.vsq,p.geq,p.beq]
    ring
  have hs : 0 < X k l + 1 := by linarith
  rw [reversible hx p.ypos p.upos p.vpos (sub_pos.mpr p.lt)
      (Real.sqrt_pos.mpr hs) (Real.sq_sqrt hs.le) p.quartic ha]
  have h := p.ratio
  unfold delta at h
  constructor <;> intro e <;> linarith only [h,e]

theorem invariant_iff (hx : 3 < X k l) : Curve (X k l) (Y k l) ↔
    2*Real.sqrt (X k l+1) < X k l ∧ Invariant k l (X k l) := by
  have hp := p.xpos
  have ht := p.tpos
  have hv := p.vpos
  have hl := p.pos
  have hd := sub_pos.mpr p.lt
  rw [p.root hx]
  unfold Invariant
  rw [← mul_assoc (4*X k l*(X k l+2)), ← second_square _ _ _ _ _ _ _ _ _
    (Real.sq_sqrt (by positivity)) p.tsq p.vsq rfl p.diff]
  constructor
  · intro h
    refine ⟨?_, by rw [h,sub_self]⟩
    have hlt : l < geom k l := by nlinarith [p.tsq, mul_pos hd hl]
    apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [mul_pos hp (sub_pos.mpr hlt)]
  · rintro ⟨h,e⟩
    have h₁ : 0 < X k l*(k+l)-2*Real.sqrt (X k l+1)*(k-l) := by
      nlinarith [mul_pos (sub_pos.mpr h) hd, mul_pos hp hl]
    exact (pow_left_inj₀ h₁.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp (sub_eq_zero.mp e)

theorem complement_curve (h : Curve (X k l) (Y k l)) :
    Curve (X (kc l) (kc k)) (Y (kc l) (kc k)) := by
  have hx := lower_bound p.xpos p.ypos h
  obtain ⟨hs,hi⟩ := (p.invariant_iff hx).mp h
  rw [p.compl.invariant_iff (by rw [p.xcompl]; exact hx),p.xcompl]
  refine ⟨hs,?_⟩
  have hb : bprod (kc l) (kc k) = k*l := by
    unfold bprod
    rw [kc_kc p.pos (p.lt.trans p.top),kc_kc (p.pos.trans p.lt) p.top,mul_comm]
  have ha : kc l * kc k = bprod k l := mul_comm _ _
  have hg : gap (kc l) (kc k) = gap k l := by
    unfold gap
    rw [hb,ha,sub_right_comm]
  have hv : geom (kc l) (kc k)*V (kc l) (kc k) = geom k l*V k l := by
    apply (pow_left_inj₀ (mul_pos p.compl.tpos p.compl.vpos).le
      (mul_pos p.tpos p.vpos).le (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,mul_pow,p.compl.tsq,p.compl.vsq,p.tsq,p.vsq,ha,hb,hg]
    ring
  unfold Invariant at *
  rw [hg,hv,kc_sq p.pos (p.lt.trans p.top),kc_sq (p.pos.trans p.lt) p.top,
    show 1-l^2-(1-k^2) = k^2-l^2 by ring]
  exact hi

end OrderedPair
end Ramanujan1103



