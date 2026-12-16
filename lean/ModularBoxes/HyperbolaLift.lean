import ModularBoxes.Reduction

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

def hyperbola {m : ℕ} (a : ZMod m) (z : Point) : Prop :=
  (z.1 : ZMod m) * (z.2 : ZMod m) = a

def hypLift (a b c : ℕ) : Bi ℤ :=
  C (X + C (a : ℤ)) * Y + C (C (b : ℤ) * X + C ((a : ℤ)*b+c))

theorem hyp_value (a b c : ℕ) (z : Point) :
    value (hypLift a b c) z = (z.1 + a) * (z.2 + b) + c := by
  simp [hypLift,value,evalEval]
  ring

theorem hyp_du (a b c : ℕ) (z : Point) :
    du (hypLift a b c) z = z.2 + b := by
  simp [hypLift,du]

theorem hyp_dv (a b c : ℕ) (z : Point) :
    dv (hypLift a b c) z = z.1 + a := by
  simp [hypLift,dv,evalEval]

theorem hyp_degree (a b c : ℕ) : DegreeLE (hypLift a b c) 2 := by
  intro i j h
  simp only [bcoeff,hypLift,coeff_add,coeff_C_mul_X,coeff_C]
  split_ifs <;> simp only [zero_add,add_zero,coeff_add,coeff_C_mul_X,coeff_X,coeff_C,coeff_zero]
  all_goals split_ifs <;> omega

theorem hyp_bound {a b c m : ℕ} (hm : 2 ≤ m) (ha : a < m) (hb : b < m) (hc : c < m) :
    CoeffBound (hypLift a b c) (m ^ 3) := by
  have h₁ : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
  have h₂ : a * b + c ≤ m ^ 3 := by
    have ht := Nat.mul_le_mul ha.le hb.le
    have hm' : m^2 * 2 ≤ m^2 * m := Nat.mul_le_mul_left _ hm
    nlinarith
  intro i j
  simp only [bcoeff,hypLift,coeff_add,coeff_C_mul_X,coeff_C]
  split_ifs <;> simp only [zero_add,add_zero,coeff_add,coeff_C_mul_X,coeff_X,coeff_C,coeff_zero]
  all_goals (try split_ifs) <;> (try simp) <;> try omega

theorem hyperbola_lifts {m H : ℕ} (hm : 2 ≤ m) {a : ZMod m} (ha : IsUnit a) :
    HasLifts m 2 3 H (hyperbola a) := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨by omega⟩
  intro A B L _ _ s hs
  let i := (A : ZMod m).val
  let j := (B : ZMod m).val
  let c := (-a).val
  have hi : i < m := ZMod.val_lt _
  have hj : j < m := ZMod.val_lt _
  have hc : c < m := ZMod.val_lt _
  have hc0 : 0 < c := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha.neg.ne_zero)
  have hcm : c.Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (by simpa [c] using ha.neg)
  refine ⟨hypLift i j c,m*c,?_,hyp_degree _ _ _,hyp_bound hm hi hj hc,by positivity,
    ?_,dvd_mul_right _ _,?_⟩
  · intro he
    have hh := hyp_value i j c (0,0)
    simp [he, value, evalEval] at hh
    have : 0 < (i : ℤ)*j+c := by positivity
    omega
  · have h₁ := Nat.mul_le_mul_left m hc.le
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) m
    nlinarith [Nat.mul_le_mul_left m h₂]
  intro z hz
  obtain ⟨⟨hx,_,hy,_⟩,he⟩ := hs z hz
  refine ⟨?_,?_,?_⟩
  · rw [hyp_value]
    positivity
  · rw [hyp_value,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((z.1 + A : ℤ) : ZMod m) * ((z.2 + B : ℤ) : ZMod m) = a at he
    simpa [i,j,c,sub_eq_add_neg] using sub_eq_zero.mpr he
  · intro p hp hv _ hd
    rw [hyp_value] at hv
    rw [hyp_dv] at hd
    have hd' : p ∣ c := Int.natCast_dvd_natCast.mp
      ((dvd_add_right (dvd_mul_of_dvd_left hd _)).mp hv)
    exact ⟨dvd_mul_of_dvd_right hd' _, hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hd' hcm)⟩

end ModularBoxes
