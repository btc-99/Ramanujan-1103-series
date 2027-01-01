import Ramanujan1103.Descent
import Ramanujan1103.Reduction

noncomputable section
namespace Ramanujan1103
open Filter Topology
variable {k l x y : ℝ}

theorem descend_eq (ha : 0 < k) (hb : k < 1) : descend k = k^2/(1+kc k)^2 := by
  have hp := (kc_range ha hb).1
  unfold descend T
  field_simp
  linarith only [kc_sq ha hb]

theorem OrderedPair.relative (p : OrderedPair k l) :
    descend l / descend k ≤ (l/k)^2 := by
  have hl := p.pos
  have hk := hl.trans p.lt
  have ht := p.compl.pos
  have hu := ht.trans p.compl.lt
  rw [descend_eq hl (p.lt.trans p.top),descend_eq hk p.top,div_pow]
  field_simp
  nlinarith [p.compl.lt]

theorem OrderedPair.relative_zero (p : OrderedPair k l) :
    Tendsto (fun n => orbit l n / orbit k n) atTop (𝓝 0) := by
  have hk := p.pos.trans p.lt
  have ht := div_pos p.pos hk
  have hu := (div_lt_one hk).mpr p.lt
  have hp (n : ℕ) := div_pos (p.iterate n).pos ((p.iterate n).pos.trans (p.iterate n).lt)
  have h (n : ℕ) : orbit l n / orbit k n ≤ (l/k)^(n+1) := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [orbit_step,orbit_step,pow_succ _ (n+1)]
      apply (p.iterate n).relative.trans
      rw [sq]
      apply mul_le_mul ih _ (hp n).le (by positivity)
      apply ih.trans
      rw [pow_succ]
      exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le hu.le)
  exact squeeze_zero (fun n => (hp n).le) h
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu).comp (tendsto_add_atTop_nat 1))

theorem OrderedPair.b_one (p : OrderedPair k l) :
    Tendsto (fun n => bprod (orbit k n) (orbit l n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((orbit_zero (p.pos.trans p.lt) p.top).pow 2)).sqrt
  have g := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((orbit_zero p.pos (p.lt.trans p.top)).pow 2)).sqrt
  simpa [bprod,kc] using h.mul g

theorem OrderedPair.gap_limit (p : OrderedPair k l) :
    Tendsto (fun n => gap (orbit k n) (orbit l n) / orbit k n ^ 2) atTop (𝓝 (1/2)) := by
  have ht := (orbit_zero (p.pos.trans p.lt) p.top).mul (orbit_zero p.pos (p.lt.trans p.top))
  have h := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub p.relative_zero).pow 2).div
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).add p.b_one) (by norm_num)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have aux {a b : ℝ} (q : OrderedPair a b) :
      (1-b/a)^2 / (1-a*b+bprod a b) = gap a b / a^2 := by
    have ha := q.pos.trans q.lt
    have hd : 0 < 1-a*b+bprod a b := by
      have e := q.gpos
      unfold gap at e
      linarith [q.bpos]
    rw [div_eq_iff hd.ne']
    field_simp
    have e := q.diff
    unfold gap at *
    linarith only [e]
  exact aux (p.iterate n)

theorem OrderedPair.ratio_limit (p : OrderedPair k l) :
    Tendsto (fun n => X (orbit k n) (orbit l n) / Y (orbit k n) (orbit l n)^2)
      atTop (𝓝 1) := by
  have h := (((p.b_one.const_mul 2).mul p.gap_limit).sqrt).div
    (((tendsto_const_nhds (x := (1:ℝ))).add p.relative_zero).sub
      (p.relative_zero.sqrt.const_mul 2)) (by norm_num)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have aux {a b : ℝ} (q : OrderedPair a b) :
      Real.sqrt (2*bprod a b*(gap a b/a^2)) / (1+b/a-2*Real.sqrt (b/a)) =
        X a b/Y a b^2 := by
    have ha := q.pos.trans q.lt
    have hb := q.pos
    have hy := q.ypos
    have hd := q.dpos
    have h₁ : Real.sqrt (b/a) = geom a b / a := by
      rw [show b/a = geom a b^2/a^2 by rw [q.tsq]; field_simp,
        Real.sqrt_div (sq_nonneg _),Real.sqrt_sq q.tpos.le,Real.sqrt_sq ha.le]
    have h₂ : 1+b/a-2*(geom a b/a) = delta a b/a := by
      unfold delta
      field_simp

    rw [h₁,h₂,← mul_div_assoc,← q.vsq,Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq q.vpos.le,Real.sqrt_sq ha.le]
    field_simp
    linarith only [q.ratio]
  exact aux (p.iterate n)

theorem shift (hx : 0 < x) (hy : 0 < y) (h : Curve x y) :
    y-x/y = 1+y/x+(y+1)^2/(x+y+2) := by
  have hp : 0 < x+y+2 := by positivity
  field_simp
  unfold Curve defect at h
  linarith only [h]

theorem inv_y_limit {A B : ℕ → ℝ} (ha : ∀ n, 0 < A n) (hb : ∀ n, 0 < B n)
    (hc : ∀ n, Curve (A n) (B n))
    (ht : Tendsto (fun n => A n / B n^2) atTop (𝓝 1)) :
    Tendsto (fun n => 1 / B n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1/B n) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub ht
    rw [sub_self] at hh
    refine squeeze_zero (fun n => (one_div_pos.mpr (hb n)).le) (fun n => ?_) hh
    have hx := ha n
    have hy := hb n
    have h : 1 ≤ B n - A n / B n := by
      rw [shift hx hy (hc n)]
      have : 0 < (B n+1)^2/(A n+B n+2) := by positivity
      linarith [div_pos hy hx]
    field_simp at h ⊢
    linarith
  exact hi

theorem shift_limit {A B : ℕ → ℝ} (ha : ∀ n, 0 < A n) (hb : ∀ n, 0 < B n)
    (hc : ∀ n, Curve (A n) (B n))
    (ht : Tendsto (fun n => A n / B n^2) atTop (𝓝 1)) :
    Tendsto (fun n => B n - A n / B n) atTop (𝓝 2) := by
  have hi := inv_y_limit ha hb hc ht
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add (hi.div ht (by norm_num))).add
    ((((tendsto_const_nhds (x := (1:ℝ))).add hi).pow 2).div
     ((ht.add hi).add ((hi.pow 2).const_mul 2)) (by norm_num))
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [shift (ha n) (hb n) (hc n)]
  have hx := ha n
  have hy := hb n
  congr 1 <;> field_simp



namespace OrderedPair
variable (p : OrderedPair k l)
include p

theorem next_exact :
    (1-X k l/Y k l^2)/k^2 =
      (gap k l/k^2)/(2*bprod k l) *
        ((X k l/Y k l^2)^2 - (1/Y k l)^6/(X k l/Y k l^2)^2) /
        (1+X k l/Y k l^2) := by
  have hx := p.xpos
  have hy := p.ypos
  have hk := p.pos.trans p.lt
  have hu := p.upos
  have ht := p.tpos
  have e := p.quartic
  unfold Quartic at e
  rw [p.geq,p.beq]
  field_simp
  linarith only [e]

theorem next_limit (h : Curve (X k l) (Y k l)) :
    Tendsto (fun n => (1-X (orbit k n) (orbit l n)/Y (orbit k n) (orbit l n)^2)/
      orbit k n^2) atTop (𝓝 (1/8)) := by
  have hi := inv_y_limit (fun n => (p.iterate n).xpos) (fun n => (p.iterate n).ypos)
    (p.persist h) p.ratio_limit
  have hr := p.ratio_limit
  have he := ((p.gap_limit.div (p.b_one.const_mul 2) (by norm_num)).mul
    ((hr.pow 2).sub ((hi.pow 6).div (hr.pow 2) (by norm_num)))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add hr) (by norm_num)
  norm_num at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simpa only [one_div,inv_pow,Pi.div_apply] using (p.iterate n).next_exact.symm

theorem scale_limit (h : Curve (X k l) (Y k l)) :
    Tendsto (fun n => X (orbit k n) (orbit l n)*orbit k n^4) atTop (𝓝 256) := by
  have hs := shift_limit (fun n => (p.iterate n).xpos) (fun n => (p.iterate n).ypos)
    (p.persist h) p.ratio_limit
  have he := p.ratio_limit.mul ((hs.div (p.next_limit h) (by norm_num)).pow 2)
  norm_num at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have aux {a b : ℝ} (q : OrderedPair a b) (hc : Curve (X a b) (Y a b)) :
      X a b/Y a b^2*((Y a b-X a b/Y a b)/((1-X a b/Y a b^2)/a^2))^2 =
      X a b*a^4 := by
    have hx := q.xpos
    have hy := q.ypos
    have ha := q.pos.trans q.lt
    have ht := (quartic_bounds (lower_bound hx hy hc) q.upos q.quartic).1
    have hn := sub_pos.mpr ht
    have he : 0 < 1-X a b/Y a b^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr ht)
    have e : (Y a b-X a b/Y a b)/((1-X a b/Y a b^2)/a^2) = Y a b*a^2 := by
      rw [div_eq_iff (by positivity)]
      field_simp

    rw [e]
    field_simp
  exact aux (p.iterate n) (p.persist h n)

theorem log_defect (h : Curve (X k l) (Y k l)) :
    Tendsto (fun n => Real.log (4/orbit l n) - 29*Real.log (4/orbit k n)) atTop (𝓝 0) := by
  have ht := (((p.b_one.const_mul 32).mul ((p.scale_limit h).pow 6)).div
    ((p.gap_limit.pow 3).const_mul (4^28)) (by norm_num))
  norm_num at ht
  have he := ht.log (by norm_num)
  rw [Real.log_one] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have aux {a b : ℝ} (q : OrderedPair a b) :
      Real.log (32*bprod a b*(X a b*a^4)^6/(4^28*(gap a b/a^2)^3)) =
      Real.log (4/b)-29*Real.log (4/a) := by
    have hb := q.pos
    have ha := hb.trans q.lt
    have hg := q.gpos
    have e : 32*bprod a b*(X a b*a^4)^6/(4^28*(gap a b/a^2)^3) =
        (4/b)/(4/a)^29 := by
      field_simp
      linarith only [q.sixth]
    rw [e,Real.log_div (by positivity) (by positivity),Real.log_pow]
    norm_num
  simpa only [show (4:ℝ)^28 = 72057594037927936 by norm_num,Pi.div_apply] using aux (p.iterate n)

/-- The analytic inputs here concern just one modulus at a time. -/
theorem degree_of_curve (h : Curve (X k l) (Y k l))
    (step : ∀ a, 0 < a → a < 1 → period (descend a) = 2 * period a)
    (asymp : ∀ a, 0 < a → a < 1 →
      Tendsto (fun n => period (orbit a n) - (2/Real.pi)*Real.log (4/orbit a n)) atTop (𝓝 0)) :
    period l = 29*period k := by
  apply degree_from_logs (orbit k) (orbit l) (fun n => period (orbit k n))
    (fun n => period (orbit l n)) _ _ (asymp k (p.pos.trans p.lt) p.top)
    (asymp l p.pos (p.lt.trans p.top)) (p.log_defect h)
  · intro n
    dsimp
    rw [orbit_step]
    exact step _ ((p.iterate n).pos.trans (p.iterate n).lt) (p.iterate n).top
  · intro n
    dsimp
    rw [orbit_step]
    exact step _ (p.iterate n).pos ((p.iterate n).lt.trans (p.iterate n).top)

end OrderedPair
end Ramanujan1103

