import ModularBoxes.SharpExponents

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- For every larger exponent the putative estimate fails for some fixed
    positive loss, with arbitrarily large composite moduli, monic graphs
    of exact degree d, and arbitrarily large side lengths. When d ≥ 4
    the same examples fit inside the square-root range. -/
theorem threshold_sharp (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1/((d : ℝ)-1) < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : ℝ) (N : ℕ),
      ∃ r H : ℕ, 2 ≤ r ∧ N < H ∧ 1 ≤ H ∧ H ≤ r^d ∧ 2 ≤ r^d ∧ ¬ (r^d).Prime ∧
        (H : ℝ) ≤ (↑(r^d : ℕ) : ℝ)^α ∧ (4 ≤ d → H^2 ≤ r^d) ∧
        (X^d : (ZMod (r^d))[X]).natDegree = d ∧
        IsUnit (X^d : (ZMod (r^d))[X]).leadingCoeff ∧
        K * (H : ℝ)^(1/(d : ℝ)+ε) <
          (count 0 (-1) H (polyGraph (X^d : (ZMod (r^d))[X])) : ℝ) := by
  obtain ⟨a,ha,hα'⟩ := choose_exponent hd hα
  obtain ⟨hs,hq,he,hq',hsq⟩ := exponent_data hd ha
  let s := (d-1)*a
  let q := d*(a+1)
  refine ⟨1/(q : ℝ),by unfold q; positivity,?_⟩
  intro K N
  obtain ⟨t,ht⟩ := exists_nat_gt (max K ((N+1 : ℕ) : ℝ))
  have ht' : N+1 < t := by exact_mod_cast (le_max_right _ _).trans_lt ht
  have ht₂ : 2 ≤ t := by omega
  have hr : 2 ≤ t^s := ht₂.trans (Nat.le_self_pow hs.ne' _)
  have hN : N < t^q := (show N < t by omega).trans_le (Nat.le_self_pow hq.ne' _)
  obtain ⟨hm,hc⟩ := power_composite hr (show 2 ≤ d by omega)
  obtain ⟨hf,hu⟩ := monomial_data hm d
  refine ⟨t^s,t^q,hr,hN,by omega,?_,hm,hc,height_vs_modulus ht₂ hα',?_,hf,hu,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hq'
  · intro h
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (hsq h)
  · exact sharp_growth (a := a) ht₂ hd hs hq rfl he ((le_max_left _ _).trans_lt ht)

/-- Without the term H^(1/d), the bound already fails for integral
    points when the entire interval sits below the modulus. -/
theorem first_term_needed (d : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : ℝ) (N : ℕ),
      ∃ m H : ℕ, N < H ∧ 1 ≤ H ∧ H^2 ≤ m ∧ 2 ≤ m ∧ ¬ m.Prime ∧
        (X^d : (ZMod m)[X]).natDegree = d ∧ IsUnit (X^d : (ZMod m)[X]).leadingCoeff ∧
        K * (H : ℝ)^ε * ((H : ℝ)/(m : ℝ)^(1/(d : ℝ))) <
          (count 0 0 H (polyGraph (X^d : (ZMod m)[X])) : ℝ) := by
  have hd₀ : d ≠ 0 := by omega
  refine ⟨1/(↑(2*d : ℕ) : ℝ),by positivity,?_⟩
  intro K N
  obtain ⟨t,ht⟩ := exists_nat_gt (max K ((N+1 : ℕ) : ℝ))
  have ht' : N+1 < t := by exact_mod_cast (le_max_right _ _).trans_lt ht
  have ht₂ : 2 ≤ t := by omega
  let H := (t^2)^d
  have hu : t ≤ H := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans (Nat.le_self_pow hd₀ _)
  have h₂ : 2 ≤ H := ht₂.trans hu
  obtain ⟨hm,hc⟩ := power_composite h₂ hd
  obtain ⟨hf,hg⟩ := monomial_data hm d
  refine ⟨H^d,H,by omega,by omega,Nat.pow_le_pow_right (by omega) hd,hm,hc,hf,hg,?_⟩
  have he : (H : ℝ)^(1/(↑(2*d : ℕ) : ℝ)) = (t : ℝ) := by
    unfold H
    rw [← pow_mul,Nat.cast_pow,one_div,Real.pow_rpow_inv_natCast (by positivity) (by positivity)]
  rw [he,Nat.cast_pow H d,one_div,Real.pow_rpow_inv_natCast (by positivity) hd₀,
    div_self (by positivity),mul_one]
  calc
    _ < (t : ℝ) * t := mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt ht) (by positivity)
    _ = (↑(t^2 : ℕ) : ℝ) := by rw [Nat.cast_pow,sq]
    _ ≤ _ := Nat.cast_le.mpr (integral_lower _ (by omega) le_rfl)

/-- In degree at least four, dropping H/m^(1/d) fails even inside
    the square-root range. -/
theorem second_term_needed (d : ℕ) (hd : 4 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : ℝ) (N : ℕ),
      ∃ m H : ℕ, N < H ∧ 1 ≤ H ∧ H^2 ≤ m ∧ 2 ≤ m ∧ ¬ m.Prime ∧
        (X^d : (ZMod m)[X]).natDegree = d ∧ IsUnit (X^d : (ZMod m)[X]).leadingCoeff ∧
        K * (H : ℝ)^ε * (H : ℝ)^(1/(d : ℝ)) <
          (count 0 (-1) H (polyGraph (X^d : (ZMod m)[X])) : ℝ) := by
  have hd' : 4 ≤ (d : ℝ) := by exact_mod_cast hd
  have hα : 1/((d : ℝ)-1) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨ε,hε,h⟩ := threshold_sharp d (by omega) 1 hα
  refine ⟨ε,hε,?_⟩
  intro K N
  obtain ⟨r,H,_,hn,hH,_,hm,hc,_,hh,hf,hg,he⟩ := h K N
  refine ⟨r^d,H,hn,hH,hh hd,hm,hc,hf,hg,?_⟩
  rwa [mul_assoc,mul_comm ((H : ℝ)^ε),← Real.rpow_add (by positivity)]

end ModularBoxes
