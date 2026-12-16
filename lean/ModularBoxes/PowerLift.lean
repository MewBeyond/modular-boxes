import ModularBoxes.Representatives

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

def powLift (k b : ℕ) (g : ℤ[X]) : Bi ℤ :=
  (Y + C (C (b : ℤ)))^k + C g

theorem pow_value (k b : ℕ) (g : ℤ[X]) (z : Point) :
    value (powLift k b g) z = (z.2 + b)^k + g.eval z.1 := by
  simp [powLift,value,evalEval]

theorem pow_du (k b : ℕ) (g : ℤ[X]) (z : Point) :
    du (powLift k b g) z = (derivative g).eval z.1 := by
  simp [powLift,du,derivative_pow]

theorem pow_dv (k b : ℕ) (g : ℤ[X]) (z : Point) :
    dv (powLift k b g) z = (k : ℤ) * (z.2+b)^(k-1) := by
  simp [powLift,dv,evalEval,derivative_pow]

theorem pow_coeff (k b : ℕ) (g : ℤ[X]) (i j : ℕ) :
    bcoeff (powLift k b g) i j =
    (if i = 0 then ((b : ℤ)^(k-j) * k.choose j) else 0) +
    (if j = 0 then g.coeff i else 0) := by
  have ht : (C (b : ℤ))^(k-j) * (↑(k.choose j) : ℤ[X]) =
      C ((b : ℤ)^(k-j) * (k.choose j : ℤ)) := by rw [map_mul,map_pow,map_natCast C (k.choose j)]
  simp only [bcoeff,powLift,coeff_add,coeff_X_add_C_pow,ht,coeff_C]
  split_ifs <;> simp

theorem pow_degree {k b d : ℕ} {g : ℤ[X]} (h : g.natDegree ≤ d) :
    DegreeLE (powLift k b g) (k+d) := by
  intro i j hij
  rw [pow_coeff]
  have h₁ : i = 0 → k.choose j = 0 := fun _ => Nat.choose_eq_zero_of_lt (by omega)
  have h₂ : j = 0 → g.coeff i = 0 :=
    fun _ => coeff_eq_zero_of_natDegree_lt (by omega)
  split_ifs <;> simp_all

theorem pow_bound {k b m : ℕ} {g : ℤ[X]} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hb : b ≤ m) (hg : ∀ i, (g.coeff i).natAbs ≤ m) :
    CoeffBound (powLift k b g) (m ^ (k+k+1)) := by
  intro i j
  rw [pow_coeff]
  have h₁ : ((b : ℤ)^(k-j) * (k.choose j : ℤ)).natAbs ≤ m^(k+k) := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hb _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left hm _))
  have h₂ := (hg i).trans (Nat.le_self_pow (by omega : k+k ≠ 0) m)
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ hm)
  split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega

theorem powLift_pos {m : ℕ} (k b : ℕ) (f : (ZMod m)[X]) {L : ℕ} {z : Point}
    (hz : InBox 0 0 L z) : 0 < value (powLift k b (repPoly f)) z := by
  rw [pow_value]
  exact add_pos_of_pos_of_nonneg
    (pow_pos (add_pos_of_pos_of_nonneg hz.2.2.1 (by positivity)) _)
    (rep_nonneg f hz.1.le)

theorem powLift_ne {m : ℕ} (k b : ℕ) (f : (ZMod m)[X]) : powLift k b (repPoly f) ≠ 0 := by
  intro he
  have hpos := powLift_pos k b f (z := (1,1)) (L := 1) (by simp [InBox])
  simp [he,value,evalEval] at hpos

end ModularBoxes
