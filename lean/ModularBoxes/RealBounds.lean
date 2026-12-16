import ModularBoxes.RealIntervals
import ModularBoxes.CurveField
import ModularBoxes.Graph

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem superelliptic_real (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) (H : ℝ), p.Prime → ¬ p ∣ k → 1 ≤ H → H ≤ p →
      ∀ f : (ZMod p)[X], f.natDegree = d → f.Separable → ∀ A B : ℝ,
        (realCount A B H (superelliptic k f) : ℝ) ≤ K * H^ε * (1 + H^2/p) := by
  obtain ⟨K,hK,h⟩ := superelliptic_boxes V D k d hk hd ε hε
  refine ⟨4*K,by positivity,?_⟩
  intro p H hp hpk hh hH f hf hs A B
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have ht := h p ⌊H⌋₊ hp hpk (Nat.floor_pos.mpr hh) (Nat.cast_le.mp (hl.trans hH)) f hf hs
  rw [mul_assoc 4 K,mul_assoc 4]
  exact (realCount_cover hh A B ht).trans (by gcongr)

theorem graph_real (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (H : ℝ), 2 ≤ m → 1 ≤ H → H ≤ Real.sqrt m →
      ∀ f : (ZMod m)[X], f.natDegree = d → IsUnit f.leadingCoeff → ∀ A B : ℝ,
        (realCount A B H (polyGraph f) : ℝ) ≤ K * H^ε *
          (H^(1/(d : ℝ)) + H/(m : ℝ)^(1/(d : ℝ))) := by
  obtain ⟨K,hK,h⟩ := kerr_mohammadi V D d hd ε hε
  refine ⟨4*K,by positivity,?_⟩
  intro m H hm hh hH f hf hc A B
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have hL : (⌊H⌋₊ : ℝ)^2 ≤ (m : ℝ) := by
    exact (pow_le_pow_left₀ (by positivity) (hl.trans hH) 2).trans (Real.sq_sqrt (by positivity)).le
  have ht := h m ⌊H⌋₊ hm (Nat.floor_pos.mpr hh) (by exact_mod_cast hL) f hf hc
  rw [mul_assoc 4 K,mul_assoc 4]
  exact (realCount_cover hh A B ht).trans (by gcongr)

theorem threshold_real (V : TwoDimVojtaReduction) (D : CurveIntegralParametrisation)
    (d : ℕ) (hd : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (H : ℝ), 2 ≤ m → 1 ≤ H →
      H ≤ (m : ℝ)^(1/((d : ℝ)-1)) →
      ∀ f : (ZMod m)[X], f.natDegree = d → IsUnit f.leadingCoeff → ∀ A B : ℝ,
        (realCount A B H (polyGraph f) : ℝ) ≤ K * H^(1/(d : ℝ)+ε) := by
  obtain ⟨K,hK,h⟩ := kerr_mohammadi_threshold V D d hd ε hε
  refine ⟨4*K,by positivity,?_⟩
  intro m H hm hh hH f hf hc A B
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have ht := h m ⌊H⌋₊ hm (Nat.floor_pos.mpr hh) (hl.trans hH) f hf hc
  rw [mul_assoc]
  exact (realCount_cover hh A B ht).trans (by gcongr)

/-- This rules out a separate necessity claim for the second term in
    degrees two and three inside the square-root range. -/
theorem small_degree_absorption {d m : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 3)
    {H : ℝ} (hh : 1 ≤ H) (hs : H^2 ≤ (m : ℝ)) :
    H/(m : ℝ)^(1/(d : ℝ)) ≤ H^(1/(d : ℝ)) := by
  have h₂ : H^(d-1) ≤ (m : ℝ) := (pow_le_pow_right₀ hh (by omega : d-1 ≤ 2)).trans hs
  have h₀ : 0 < H := by linarith
  have hm : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity : 0 < H^2) hs
  have hdm : H^d ≤ H*m := by
    calc
      _ = H*H^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ h₀.le
  have hr := Real.rpow_le_rpow (by positivity) hdm (by positivity : 0 ≤ (d : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
    Real.mul_rpow (by positivity) (by positivity)] at hr
  rw [one_div,div_le_iff₀ (by positivity)]
  exact hr

end ModularBoxes
