import Ramanujan1103.Degree

noncomputable section
namespace Ramanujan1103
open Filter Topology Set
variable {k l : ℝ}

theorem xy_cont (hk : 0 < k) (hk' : k < 1) (hl : 0 < l) (hl' : l < 1) :
    ContinuousAt (X k) l ∧ ContinuousAt (Y k) l := by
  have ht : 0 < geom k l := Real.sqrt_pos.2 (mul_pos hk hl)
  have hb : 0 < bprod k l := mul_pos (kc_range hk hk').1 (kc_range hl hl').1
  have hu : 0 < U k l := Real.rpow_pos_of_pos (div_pos hb (by positivity)) _
  have ct : ContinuousAt (geom k) l := by unfold geom; fun_prop
  have cb : ContinuousAt (bprod k) l := by unfold bprod kc; fun_prop
  have cu : ContinuousAt (U k) l := by
    unfold U
    exact (cb.div (continuousAt_const.mul ct) (by positivity)).rpow_const (Or.inr (by norm_num))
  have cg : ContinuousAt (gap k) l := by unfold gap; fun_prop
  have cd : ContinuousAt (delta k) l := by unfold delta; fun_prop
  exact ⟨(cg.div ((continuousAt_const.mul ct).mul cu) (by positivity)).sqrt,
    (cd.div ((continuousAt_const.mul ct).mul (cu.pow 2)) (by positivity)).sqrt⟩

def normDefect (q w : ℝ) := (q+w)^2*(q+w+2*w^2)-q*(q+w^2)*(1+w)
def qcoord (k l : ℝ) := Real.sqrt (2*bprod k l*gap k l)/delta k l
def wcoord (k l : ℝ) := (16*geom k l*bprod k l^2/delta k l^3)^((1:ℝ)/6)

theorem OrderedPair.scaled (p : OrderedPair k l) :
    normDefect (qcoord k l) (wcoord k l) =
      defect (X k l) (Y k l) / Y k l^6 := by
  have hx := p.xpos
  have hy := p.ypos
  have hd := p.dpos
  have ht := p.tpos
  have hb := p.bpos
  have hu := p.upos
  have hq : qcoord k l = X k l / Y k l^2 := by
    unfold qcoord
    rw [← p.vsq,Real.sqrt_sq p.vpos.le]
    field_simp
    linarith only [p.ratio]
  have hw : wcoord k l = 1 / Y k l := by
    unfold wcoord
    have ha : 0 < 16*geom k l*bprod k l^2/delta k l^3 := by positivity
    apply (pow_left_inj₀ (Real.rpow_pos_of_pos ha _).le (by positivity)
      (by decide : (6:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast ha.le,show (1:ℝ)/6*↑(6:ℕ) = 1 by norm_num,Real.rpow_one,
        p.deq,p.beq]
    field_simp
    ring
  rw [hq,hw]
  unfold normDefect defect
  field_simp


theorem left_sign (ha : 0 < k) (hb : k < 1) :
    ∃ l, OrderedPair k l ∧ defect (X k l) (Y k l) < 0 := by
  have h := kc_range ha hb
  have ht : geom k 0 = 0 := by simp [geom]
  have hd : delta k 0 = k := by simp [delta,ht]
  have hc : bprod k 0 = kc k := by simp [bprod,kc]
  have hg : gap k 0 = 1-kc k := by simp [gap,hc]
  have hw : wcoord k 0 = 0 := by
    simp [wcoord,ht]
  have hq : 0 < qcoord k 0 ∧ qcoord k 0 < 1 := by
    unfold qcoord
    rw [hd,hc,hg]
    have hp : 0 < 2*kc k*(1-kc k) := mul_pos (mul_pos (by norm_num) h.1) (sub_pos.mpr h.2)
    refine ⟨div_pos (Real.sqrt_pos.2 hp) ha,(div_lt_one ha).mpr ?_⟩
    nlinarith [Real.sq_sqrt hp.le,kc_sq ha hb,sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.ne')]
  have hs : normDefect (qcoord k 0) (wcoord k 0) < 0 := by
    rw [hw]
    unfold normDefect
    linarith only [mul_pos (sq_pos_of_pos hq.1) (sub_pos.mpr hq.2)]
  have ct : ContinuousAt (geom k) 0 := by unfold geom; fun_prop
  have cb : ContinuousAt (bprod k) 0 := by unfold bprod kc; fun_prop
  have cg : ContinuousAt (gap k) 0 := by unfold gap; fun_prop
  have cd : ContinuousAt (delta k) 0 := by unfold delta; fun_prop
  have hn : 0 < delta k 0 := by rwa [hd]
  have cq : ContinuousAt (qcoord k) 0 := by
    unfold qcoord
    exact (((continuousAt_const.mul cb).mul cg).sqrt).div cd hn.ne'
  have cw : ContinuousAt (wcoord k) 0 := by
    unfold wcoord
    exact (((continuousAt_const.mul ct).mul (cb.pow 2)).div (cd.pow 3)
      (pow_ne_zero _ hn.ne')).rpow_const (Or.inr (by norm_num))
  have cf : ContinuousAt (fun l => normDefect (qcoord k l) (wcoord k l)) 0 := by
    unfold normDefect
    fun_prop
  have he := cf.continuousWithinAt (s := Ioi (0:ℝ)) |>.eventually (gt_mem_nhds hs)
  have h₁ : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l := self_mem_nhdsWithin
  have h₂ : ∀ᶠ l in 𝓝[>] (0:ℝ), l < k := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  obtain ⟨l,hl,hl',hf⟩ := (h₁.and (h₂.and he)).exists
  have p : OrderedPair k l := ⟨hl,hl',hb⟩
  refine ⟨l,p,?_⟩
  change normDefect (qcoord k l) (wcoord k l) < 0 at hf
  rw [p.scaled] at hf
  rw [div_lt_iff₀ (pow_pos p.ypos _), zero_mul] at hf
  exact hf

theorem exists_curve (ha : 0 < k) (hb : k < 1) :
    ∃ l, OrderedPair k l ∧ Curve (X k l) (Y k l) := by
  obtain ⟨a,p,hn⟩ := left_sign ha hb
  have hx : X k k = 0 := by
    have h : gap k k = 0 := by
      unfold gap bprod
      nlinarith [kc_sq ha hb]
    simp [X,h]
  have hy : Y k k = 0 := by
    have h : delta k k = 0 := by
      unfold delta geom
      rw [← sq,Real.sqrt_sq ha.le]
      ring
    simp [Y,h]
  obtain ⟨cx,cy⟩ := xy_cont ha hb ha hb
  have he : ∀ᶠ l in 𝓝[<] k, a < l ∧ X k l < 1 ∧ Y k l < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (lt_mem_nhds p.lt).and ((cx.eventually (gt_mem_nhds (by rw [hx]; norm_num))).and
      (cy.eventually (gt_mem_nhds (by rw [hy]; norm_num))))
  have h₁ : ∀ᶠ l in 𝓝[<] k, l < k := self_mem_nhdsWithin
  obtain ⟨b,hb',hab,hx',hy'⟩ := (h₁.and he).exists
  have q : OrderedPair k b := ⟨p.pos.trans hab,hb',hb⟩
  have hp : 0 ≤ defect (X k b) (Y k b) := by
    have hm := mul_pos q.xpos q.ypos
    have ht : (X k b+1)*(Y k b+1) < 4 := by nlinarith [q.xpos,q.ypos]
    unfold defect
    nlinarith [mul_lt_mul_of_pos_left ht hm,
      mul_nonneg (sq_nonneg (X k b+Y k b)) (add_pos q.xpos q.ypos).le,
      sq_nonneg (X k b-Y k b)]
  have hf : ContinuousOn (fun r => defect (X k r) (Y k r)) (Icc a b) := by
    intro r hr
    obtain ⟨u,v⟩ := xy_cont ha hb (p.pos.trans_le hr.1) (hr.2.trans_lt (q.lt.trans hb))
    apply ContinuousAt.continuousWithinAt
    unfold defect
    fun_prop
  obtain ⟨l,hl,e⟩ := intermediate_value_Icc hab.le hf (show (0:ℝ) ∈
    Icc (defect (X k a) (Y k a)) (defect (X k b) (Y k b)) from ⟨hn.le,hp⟩)
  exact ⟨l,⟨p.pos.trans_le hl.1,hl.2.trans_lt q.lt,hb⟩,e⟩

end Ramanujan1103


