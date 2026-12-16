import ModularBoxes.PowerLift

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {m H d : ℕ}

def polyGraph (f : (ZMod m)[X]) (z : Point) : Prop :=
  (z.2 : ZMod m) = f.eval (z.1 : ZMod m)

/-- Lift B - f(X+A). The second partial of v + lift is identically 1. -/
def graphPoly (f : (ZMod m)[X]) (A B : ℤ) : ℤ[X] :=
  repPoly (-translate f A + C (B : ZMod m))

@[simp] theorem degree_graphPoly [NeZero m] (f : (ZMod m)[X]) (A B : ℤ) :
    (graphPoly f A B).natDegree = f.natDegree := by
  rw [graphPoly,degree_rep,natDegree_add_C,natDegree_neg,translate_degree]

theorem unit_graphPoly [NeZero m] {f : (ZMod m)[X]}
    (hf : 0 < f.natDegree) (hc : IsUnit f.leadingCoeff) (A B : ℤ) :
    m.Coprime (graphPoly f A B).leadingCoeff.natAbs := by
  have hlt : (C (B : ZMod m)).natDegree < (-translate f A).natDegree := by
    rw [natDegree_C,natDegree_neg,translate_degree]
    exact hf
  rw [graphPoly,lc_rep,leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),
    leadingCoeff_neg,translate_lead,Int.natAbs_natCast,Nat.coprime_comm,
    ← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  exact hc.neg

theorem graph_divides [NeZero m] {f : (ZMod m)[X]} {A B : ℤ} {z : Point}
    (h : polyGraph f (z.1 + A,z.2 + B)) :
    (m : ℤ) ∣ z.2 + (graphPoly f A B).eval z.1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,graphPoly,Int.cast_add,eval_rep,
    eval_add,eval_neg,translate_eval,eval_C,add_comm (-(f.eval _)),← add_assoc]
  change ((z.2+B : ℤ) : ZMod m) = f.eval ((z.1+A : ℤ) : ZMod m) at h
  simpa only [Int.cast_add,sub_eq_add_neg] using sub_eq_zero.mpr h

theorem graph_lifts (hm : 2 ≤ m) {f : (ZMod m)[X]} (hf : f.natDegree = d) :
    HasLifts m (1+d) 3 H (polyGraph f) := by
  haveI : NeZero m := ⟨by omega⟩
  intro A B L _ _ s hs
  let w := -translate f A + C (B : ZMod m)
  have hg : (graphPoly f A B).natDegree ≤ d := by rw [degree_graphPoly,hf]
  refine ⟨powLift 1 0 (graphPoly f A B),m,powLift_ne _ _ w,pow_degree hg,
    pow_bound hm (by decide) (Nat.zero_le _) (rep_bound w),by omega,
    Nat.le_self_pow (by decide) _,dvd_refl _,?_⟩
  intro z hz
  refine ⟨(powLift_pos 1 0 w (hs z hz).1).ne',?_,?_⟩
  · simpa [pow_value] using graph_divides (z := z) (hs z hz).2
  · intro p hp _ _ hdv
    rw [pow_dv] at hdv
    have h : (p : ℤ) ∣ (1 : ℤ) := by simpa using hdv
    exact (hp.not_dvd_one (Int.natCast_dvd.mp h)).elim

end ModularBoxes
