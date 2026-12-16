import ModularBoxes.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- The smallest divisor above T is either prime or at most T squared.
No squarefreeness is needed. -/
theorem select_divisor {m T : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ T) :
    ∃ n : ℕ, 0 < n ∧ n ∣ m ∧ (n = m ∨ T < n) ∧ (n ≤ T ^ 2 ∨ n.Prime) := by
  by_cases h : m ≤ T
  · exact ⟨m,hm,dvd_refl _,Or.inl rfl,Or.inl (h.trans (Nat.le_self_pow (by decide) T))⟩
  have hex : ∃ n : ℕ, n ∣ m ∧ T < n := ⟨m,dvd_refl _,by omega⟩
  let n := Nat.find hex
  have hh : n ∣ m ∧ T < n := Nat.find_spec hex
  have hmin (k : ℕ) (hk : k ∣ n) (hkn : k < n) : k ≤ T := by
    by_contra! hb
    exact (Nat.not_le_of_gt hkn) (Nat.find_min' hex ⟨hk.trans hh.1,hb⟩)
  refine ⟨n,by omega,hh.1,Or.inr hh.2,?_⟩
  by_cases hn : n.Prime
  · exact Or.inr hn
  obtain ⟨k,hk,hk',hk''⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hn
  have h₁ := hmin k hk hk''
  have h₂ := hmin (n / k) (Nat.div_dvd_of_dvd hk)
    (Nat.div_lt_self (by omega) (by omega))
  left
  calc
    n = k * (n/k) := (Nat.mul_div_cancel' hk).symm
    _ ≤ T * T := Nat.mul_le_mul h₁ h₂
    _ = _ := (sq T).symm

theorem few_factors (C : ℕ) (hc : 1 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n →
      (C : ℝ) ^ n.primeFactors.card ≤ K * (n : ℝ)^δ := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((C : ℝ) ^ δ⁻¹)
  have hc' : (1 : ℝ) ≤ C := by exact_mod_cast hc
  refine ⟨(C : ℝ) ^ b, one_le_pow₀ hc', ?_⟩
  intro n hn
  let t := n.primeFactors.filter (fun p => ¬ p < b)
  have hsmall : (n.primeFactors.filter (fun p => p < b)).card ≤ b := by
    exact (Finset.card_le_card (t := Finset.range b) fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2).trans_eq (Finset.card_range b)
  have hbnd (p : ℕ) (hp : p ∈ t) : (C : ℝ) ≤ (p : ℝ) ^ δ := by
    have hbp : b ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
    have h₁ := Real.rpow_le_rpow (by positivity) (hb.le.trans (Nat.cast_le.mpr hbp)) hδ.le
    rwa [Real.rpow_inv_rpow (by positivity) hδ.ne'] at h₁
  have ht : (∏ _p ∈ t, (C : ℝ)) ≤ (n : ℝ)^δ := by
    refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg C) hbnd).trans ?_
    rw [Real.finset_prod_rpow t (fun p => (p : ℝ)) (by intros; positivity),
        ← Nat.cast_prod]
    have hd := (Finset.prod_dvd_prod_of_subset t n.primeFactors (fun p => p)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)) hδ.le
  rw [← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p < b) (fun _ => (C : ℝ)),Finset.prod_const]
  exact mul_le_mul (pow_le_pow_right₀ hc' hsmall) ht
    (Finset.prod_nonneg (by intros; positivity)) (by positivity)

theorem divisor_cost (C d : ℕ) (hc : 1 ≤ C) (hd : 1 ≤ d)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m H : ℕ, 1 ≤ m → 1 ≤ H →
      ∃ n : ℕ, 0 < n ∧ n ∣ m ∧ (n = m ∨ H ^ d < n) ∧
        (C : ℝ) ^ n.primeFactors.card ≤ K * (H : ℝ) ^ η := by
  let e := d * 2
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr (by unfold e; omega)
  obtain ⟨K,hK,h⟩ := few_factors C hc (η / e) (by positivity)
  refine ⟨max K C,hK.trans (le_max_left _ _),?_⟩
  intro m H hm hH
  obtain ⟨n,hn,hnm,heq,hs⟩ := select_divisor hm (one_le_pow₀ hH : 1 ≤ H ^ d)
  refine ⟨n,hn,hnm,heq,?_⟩
  rcases hs with hs | hp
  · have hpow : (n : ℝ) ≤ (H : ℝ)^e := by
      unfold e
      rw [pow_mul]
      exact_mod_cast hs
    have h' := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ η / (e : ℝ))
    rw [← Real.rpow_natCast_mul (by positivity),
        mul_div_cancel₀ η he.ne'] at h'
    exact (h n hn).trans (mul_le_mul (le_max_left _ _) h'
      (by positivity) (by positivity))
  · rw [hp.primeFactors,Finset.card_singleton,pow_one]
    exact (le_max_right K (C : ℝ)).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast hH) hη.le))

end ModularBoxes
