import ModularBoxes.Obstructions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/- Choose integral exponents so that r = t^s, H = t^q, q = s+a+d.
   Thus H/r is t^(a+d), versus t^(a+2) in the proposed upper bound. -/
variable {d a : ℕ} {α : ℝ}

theorem choose_exponent (hd : 3 ≤ d) (hα : 1/((d : ℝ)-1) < α) :
    ∃ a : ℕ, 2 ≤ a ∧
      ((d*(a+1) : ℕ) : ℝ) ≤ (↑(((d-1)*a)*d : ℕ) : ℝ)*α := by
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hx : 1 < ((d : ℝ)-1)*α := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < (d : ℝ)-1)).mp hα
  obtain ⟨a,ha⟩ := exists_nat_gt (max 2 (1/(((d : ℝ)-1)*α-1)))
  have ha' : 2 ≤ a := by exact_mod_cast ((le_max_left _ _).trans ha.le : (2 : ℝ) ≤ a)
  have h1 : 1 < (a : ℝ)*(((d : ℝ)-1)*α-1) :=
    (div_lt_iff₀ (by linarith)).mp ((le_max_right ..).trans_lt ha)
  refine ⟨a,ha',?_⟩
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_one]
  linarith [mul_lt_mul_of_pos_left h1 (show 0 < (d : ℝ) by linarith)]

theorem exponent_data (hd : 3 ≤ d) (ha : 2 ≤ a) :
    0 < (d-1)*a ∧ 0 < d*(a+1) ∧
    (d-1)*a+(a+d) = d*(a+1) ∧ d*(a+1) ≤ (d-1)*a*d ∧
    (4 ≤ d → d*(a+1)*2 ≤ (d-1)*a*d) := by
  have h₁ := Nat.mul_le_mul_right a (show 2 ≤ d-1 by omega)
  refine ⟨by omega,by positivity,?_,?_,?_⟩
  · rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    have := Nat.le_mul_of_pos_left a (show 0 < d by omega)
    omega
  · rw [mul_comm d]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro h
    rw [mul_assoc d,mul_comm d]
    have := Nat.mul_le_mul_right a (show 3 ≤ d-1 by omega)
    exact Nat.mul_le_mul_right _ (by omega)

theorem power_height {t q : ℕ} (ht : 2 ≤ t) (hq : 0 < q)
    (he : q = d*(a+1)) (hd : 3 ≤ d) :
    (↑(t^q : ℕ) : ℝ)^(1/(d : ℝ)+1/(q : ℝ)) = (t : ℝ)^(a+2) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hqa : (q : ℝ) = (d : ℝ)*(a+1) := by exact_mod_cast he
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_add,mul_one_div_cancel hq',
    show (q : ℝ)*(1/d) = (a : ℝ)+1 by rw [hqa]; field_simp,
    show (a : ℝ)+1+1 = ↑(a+2 : ℕ) by push_cast; ring,Real.rpow_natCast]

theorem height_vs_modulus {s q t : ℕ} (ht : 2 ≤ t)
    (hα : (q : ℝ) ≤ (↑(s*d : ℕ) : ℝ)*α) :
    (↑(t^q : ℕ) : ℝ) ≤ (↑((t^s)^d : ℕ) : ℝ)^α := by
  rw [← pow_mul,Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ t by omega) hα

theorem sharp_growth {s q t : ℕ} (ht : 2 ≤ t) (hd : 3 ≤ d) (hs : 0 < s) (hq : 0 < q)
    (he : q = d*(a+1)) (h' : s+(a+d) = q) {K : ℝ} (hK : K < t) :
    K * (↑(t^q : ℕ) : ℝ)^(1/(d : ℝ)+1/(q : ℝ)) <
      (count 0 (-1) (t^q) (polyGraph (X^d : (ZMod ((t^s)^d))[X])) : ℝ) := by
  have hr : 2 ≤ t^s := ht.trans (Nat.le_self_pow hs.ne' _)
  have hH : 1 ≤ t^q := one_le_pow₀ (by omega)
  have hh := monomial_lower d hr hH
  have htq : t^q/(t^s) = t^(a+d) := by
    rw [← h',pow_add,Nat.mul_div_cancel_left _ (by positivity)]
  rw [htq] at hh
  rw [power_height ht hq he hd]
  calc
    _ < (t : ℝ) * (t : ℝ)^(a+2) := mul_lt_mul_of_pos_right hK (by positivity)
    _ = (t : ℝ)^(a+3) := (pow_succ' _ _).symm
    _ ≤ (t : ℝ)^(a+d) := pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ t by omega) (by omega)
    _ ≤ _ := by exact_mod_cast hh

end ModularBoxes
