import Ramanujan1103.Period
import Ramanujan1103.Existence

noncomputable section
namespace Ramanujan1103
open Filter Topology

theorem modular_iff_of_period_laws
    (step : ∀ a, 0 < a → a < 1 → period (descend a) = 2 * period a)
    (asymp : ∀ a, 0 < a → a < 1 →
      Tendsto (fun n => period (orbit a n) - (2/Real.pi)*Real.log (4/orbit a n)) atTop (𝓝 0))
    {k l : ℝ} (p : OrderedPair k l) :
    period l = 29*period k ↔
      1/(X k l+1)+1/(Y k l+1) = X k l*Y k l/(X k l+Y k l)^2 := by
  rw [← curve_iff p.xpos p.ypos]
  refine ⟨fun h => ?_,fun h => p.degree_of_curve h step asymp⟩
  obtain ⟨m,q,hm⟩ := exists_curve (p.pos.trans p.lt) p.top
  have e : l = m := period_inj ⟨p.pos,p.lt.trans p.top⟩ ⟨q.pos,q.lt.trans q.top⟩
    (h.trans (q.degree_of_curve hm step asymp).symm)
  rwa [e]

end Ramanujan1103
