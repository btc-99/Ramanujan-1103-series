import Ramanujan1103.Evaluation

noncomputable section
namespace Ramanujan1103

def kc (k : ℝ) := Real.sqrt (1-k^2)
def T (k : ℝ) := (1-k)/(1+k)
def K (k : ℝ) := ∫ θ in (0:ℝ)..Real.pi/2, 1 / Real.sqrt (1-k^2 * Real.sin θ ^ 2)
def period (k : ℝ) := K (kc k) / K k
def height (k : ℝ) := Real.log ((1-k^2)/(2*k))

structure OrderedPair (k l : ℝ) : Prop where
  pos : 0 < l
  lt : l < k
  top : k < 1

variable {k l : ℝ}

theorem kc_sq (ha : 0 < k) (hb : k < 1) : kc k ^ 2 = 1-k^2 :=
  Real.sq_sqrt (by nlinarith)

theorem kc_range (ha : 0 < k) (hb : k < 1) : 0 < kc k ∧ kc k < 1 := by
  have h := kc_sq ha hb
  have hn : 0 ≤ kc k := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem kc_kc (ha : 0 < k) (hb : k < 1) : kc (kc k) = k := by
  unfold kc at *
  rw [Real.sq_sqrt (show 0 ≤ 1-k^2 by nlinarith), sub_sub_cancel, Real.sqrt_sq ha.le]

theorem OrderedPair.compl (p : OrderedPair k l) : OrderedPair (kc l) (kc k) := by
  obtain ⟨a,b,c⟩ := p
  have h := kc_range (a.trans b) c
  have g := kc_range a (b.trans c)
  refine ⟨h.1, ?_, g.2⟩
  nlinarith [kc_sq (a.trans b) c, kc_sq a (b.trans c), h.1, g.1]

theorem OrderedPair.reflect (p : OrderedPair k l) : OrderedPair (T l) (T k) := by
  obtain ⟨a,b,c⟩ := p
  have hk := a.trans b
  unfold T
  refine ⟨div_pos (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

def bprod (k l : ℝ) := kc k * kc l
def geom (k l : ℝ) := Real.sqrt (k*l)
def gap (k l : ℝ) := 1-k*l-bprod k l
def delta (k l : ℝ) := k+l-2*geom k l
def U (k l : ℝ) := (bprod k l / (2*geom k l)) ^ ((1:ℝ)/3)
-- The two cube roots in (xy) are 2t*u and 2t*u², where t = √(kl).
def X (k l : ℝ) := Real.sqrt (gap k l / (4*geom k l*U k l))
def Y (k l : ℝ) := Real.sqrt (delta k l / (4*geom k l*U k l^2))
def V (k l : ℝ) := 4*geom k l*U k l^2*X k l

namespace OrderedPair
variable (p : OrderedPair k l)
include p

theorem bpos : 0 < bprod k l :=
  mul_pos (kc_range (p.pos.trans p.lt) p.top).1 (kc_range p.pos (p.lt.trans p.top)).1
theorem tpos : 0 < geom k l := Real.sqrt_pos.2 (mul_pos (p.pos.trans p.lt) p.pos)
theorem tsq : geom k l ^ 2 = k*l := Real.sq_sqrt (mul_pos (p.pos.trans p.lt) p.pos).le

theorem diff : (k-l)^2 = gap k l * (gap k l + 2*bprod k l) := by
  unfold gap bprod
  have h : (kc k * kc l)^2 = (1-k^2)*(1-l^2) := by
    rw [mul_pow, kc_sq (p.pos.trans p.lt) p.top, kc_sq p.pos (p.lt.trans p.top)]
  linarith only [h]

theorem gpos : 0 < gap k l := by
  have hh : 0 < gap k l + 2*bprod k l := by
    unfold gap
    nlinarith [p.bpos, p.pos, p.lt, p.top, mul_pos (sub_pos.mpr p.top) p.pos]
  exact pos_of_mul_pos_left (p.diff ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr p.lt.ne') :
    0 < gap k l * (gap k l + 2*bprod k l)) hh.le

theorem dpos : 0 < delta k l := by
  have h : 0 < k+l+2*geom k l := by linarith [p.tpos,p.pos,p.lt]
  apply pos_of_mul_pos_left _ h.le
  unfold delta
  linarith only [p.tsq, sq_pos_of_ne_zero (sub_ne_zero.mpr p.lt.ne')]

theorem upos : 0 < U k l :=
  Real.rpow_pos_of_pos (div_pos p.bpos (mul_pos (by norm_num) p.tpos)) _
theorem cube : U k l ^ 3 = bprod k l / (2*geom k l) := by
  unfold U
  rw [← Real.rpow_mul_natCast (div_pos p.bpos (mul_pos (by norm_num) p.tpos)).le]
  norm_num

theorem beq : bprod k l = 2*geom k l*U k l^3 := by
  rw [p.cube, mul_div_cancel₀ _ (mul_pos (by norm_num) p.tpos).ne']

theorem xpos : 0 < X k l := by
  have ht := p.tpos
  have hu := p.upos
  exact Real.sqrt_pos.2 (div_pos p.gpos (by positivity))
theorem ypos : 0 < Y k l := by
  have ht := p.tpos
  have hu := p.upos
  exact Real.sqrt_pos.2 (div_pos p.dpos (by positivity))
theorem vpos : 0 < V k l := by
  unfold V
  have ht := p.tpos
  have hu := p.upos
  have hx := p.xpos
  positivity

theorem geq : gap k l = 4*geom k l*U k l*X k l^2 := by
  have ht := p.tpos
  have hu := p.upos
  unfold X
  rw [Real.sq_sqrt (div_pos p.gpos (by positivity)).le, mul_div_cancel₀ _ (by positivity)]
theorem deq : delta k l = 4*geom k l*U k l^2*Y k l^2 := by
  have ht := p.tpos
  have hu := p.upos
  unfold Y
  rw [Real.sq_sqrt (div_pos p.dpos (by positivity)).le, mul_div_cancel₀ _ (by positivity)]

theorem vsq : V k l ^ 2 = 2*bprod k l*gap k l := by
  rw [p.beq,p.geq]
  unfold V
  ring

theorem ratio : Y k l ^ 2 * V k l = X k l * delta k l := by
  rw [p.deq]
  unfold V
  ring

theorem quartic : Quartic (X k l) (Y k l) (U k l) := by
  have h : delta k l * (delta k l + 4*geom k l) =
      gap k l * (gap k l + 2*bprod k l) := by
    rw [← p.diff]
    unfold delta
    linarith only [p.tsq]
  rw [p.deq,p.geq,p.beq] at h
  have ht := p.tpos
  have hu := p.upos
  unfold Quartic
  apply mul_left_cancel₀ (show 16*geom k l^2*U k l^2 ≠ 0 by positivity)
  linarith only [h]

theorem sixth : 32*(k*l)*bprod k l * X k l^6 = gap k l^3 := by
  rw [p.geq,p.beq,← p.tsq]
  ring

theorem factors : product (X k l) (Y k l) (U k l) =
    ((1-k*l)/bprod k l) * ((k+l)/(2*geom k l)) := by
  have ht := p.tpos
  have hu := p.upos
  unfold product
  congr 1
  · rw [show 1-k*l = gap k l + bprod k l by unfold gap; ring, p.geq,p.beq]
    field_simp
    ring
  · rw [show k+l = delta k l + 2*geom k l by unfold delta; ring, p.deq]
    field_simp
    ring

theorem xcompl : X (kc l) (kc k) = X k l := by
  have h := p.compl.sixth
  have hb : bprod (kc l) (kc k) = k*l := by
    unfold bprod
    rw [kc_kc p.pos (p.lt.trans p.top),kc_kc (p.pos.trans p.lt) p.top,mul_comm]
  have ha : kc l * kc k = bprod k l := mul_comm _ _
  unfold gap at h
  rw [hb,ha,sub_right_comm] at h
  have he : X (kc l) (kc k)^6 = X k l^6 := by
    have hk := p.pos.trans p.lt
    have hl := p.pos
    have hp := p.bpos
    apply mul_left_cancel₀ (show 32*(k*l)*bprod k l ≠ 0 by positivity)
    rw [p.sixth]
    unfold gap
    linarith only [h]
  exact (pow_left_inj₀ p.compl.xpos.le p.xpos.le (by decide : (6:ℕ) ≠ 0)).mp he

end OrderedPair
end Ramanujan1103

