import ModularBoxes.Sylvester
import Mathlib.FieldTheory.Separable
import ModularBoxes.Representatives

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {p d : ℕ}

theorem det_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) (B : ℕ) (h : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ Fintype.card (Equiv.Perm ι) * B ^ Fintype.card ι := by
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Int.natCast_natAbs,Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro σ _
  have hs := congrArg (Nat.cast : ℕ → ℤ) (Int.units_natAbs (Equiv.Perm.sign σ))
  rw [Int.natCast_natAbs,Nat.cast_one] at hs
  simp only [Int.cast_id,abs_mul,hs,one_mul,Finset.abs_prod]
  rw [← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  rw [← Int.natCast_natAbs]
  exact Nat.cast_le.mpr (h _ _)

theorem shifted_bound (g : ℤ[X]) (B : ℕ) (h : ∀ i, (g.coeff i).natAbs ≤ B) (s i : ℕ) :
    ((X^s * g).coeff i).natAbs ≤ B := by
  rw [coeff_X_pow_mul']
  split
  · exact h _
  · simp

theorem deriv_bound (g : ℤ[X]) (hg : g.natDegree ≤ d)
    (h : ∀ i, (g.coeff i).natAbs ≤ p) (i : ℕ) :
    ((derivative g).coeff i).natAbs ≤ p * d := by
  rw [coeff_derivative,Int.natAbs_mul]
  by_cases hi : i+1 ≤ d
  · exact Nat.mul_le_mul (h _) (by omega)
  · simp [coeff_eq_zero_of_natDegree_lt (show g.natDegree < i+1 by omega)]

/-- A degree-only exponent for the primes at which the two polynomials
    could acquire a common zero. -/
def detExp (d : ℕ) : ℕ := Fintype.card (Equiv.Perm (Idx d)) * d^(d+d) + (d+d)

def detBudget (d : ℕ) (g : ℤ[X]) : ℕ := (syl d g (derivative g)).det.natAbs

theorem detBudget_le (hp : 2 ≤ p) (hd : 0 < d) (g : ℤ[X]) (hg : g.natDegree ≤ d)
    (h : ∀ i, (g.coeff i).natAbs ≤ p) : detBudget d g ≤ p ^ detExp d := by
  unfold detBudget
  refine (det_bound _ (p*d) ?_).trans ?_
  · intro i j
    cases j with
    | inl j => exact shifted_bound g _ (fun t => (h t).trans (Nat.le_mul_of_pos_right _ hd)) _ _
    | inr j => exact shifted_bound _ _ (deriv_bound g hg h) _ _
  · rw [show Fintype.card (Idx d) = d+d by simp [Idx],detExp,mul_pow,pow_add p _ (d+d)]
    have hK : ∀ K : ℕ, K ≤ p^K :=
      fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
    rw [mul_comm (p^(d+d)),← mul_assoc]
    exact Nat.mul_le_mul_right _ (hK _)

theorem detBudget_dvd {ℓ : ℕ} (g : ℤ[X]) : ℓ ∣ detBudget d g ↔
    (syl d (red ℓ g) (derivative (red ℓ g))).det = 0 := by
  unfold detBudget red
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,derivative_map,← map_syl]
  rfl

theorem detBudget_avoids [Fact p.Prime] (hd : 0 < d)
    {f : (ZMod p)[X]} (hf : f.natDegree = d) (hs : f.Separable) :
    ¬ p ∣ detBudget d (repPoly f) := by
  rw [detBudget_dvd,red_rep]
  exact syl_nonzero hd hf ((natDegree_derivative_le _).trans (by omega)) hs

theorem detBudget_contains {ℓ : ℕ} (hl : ℓ.Prime) (hd : 0 < d)
    {g : ℤ[X]} (hg : g.natDegree ≤ d) (t : ℤ)
    (h : (ℓ : ℤ) ∣ g.eval t) (h' : (ℓ : ℤ) ∣ (derivative g).eval t) :
    ℓ ∣ detBudget d g := by
  letI : Fact ℓ.Prime := ⟨hl⟩
  rw [detBudget_dvd]
  have ht := (red_degree ℓ g).trans hg
  apply syl_zero hd ht ((natDegree_derivative_le _).trans (by omega)) (t : ZMod ℓ)
  · rwa [red_eval,ZMod.intCast_zmod_eq_zero_iff_dvd]
  · have he : derivative (red ℓ g) = red ℓ (derivative g) := derivative_map ..
    rwa [he,red_eval,ZMod.intCast_zmod_eq_zero_iff_dvd]

end ModularBoxes
