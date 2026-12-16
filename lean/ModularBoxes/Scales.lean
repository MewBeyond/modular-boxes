import ModularBoxes.Grid

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem tile_scale {H : ℕ} {W : ℝ} (hw : 1 ≤ W) (hh : W ≤ H) :
    ∃ L N : ℕ, 0 < L ∧ L ≤ H ∧ H ≤ N * L ∧
      (L : ℝ) ≤ W ∧ (N : ℝ) * W ≤ 3 * H := by
  let L := ⌊W⌋₊
  let N := ⌈(H : ℝ) / L⌉₊
  have hL : 0 < L := Nat.floor_pos.mpr hw
  have hw' : (L : ℝ) ≤ W := Nat.floor_le (by linarith)
  have l : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have l' : (0 : ℝ) < L := by positivity
  have hw2 : W ≤ 2 * (L : ℝ) := by
    have : W < (L : ℝ) + 1 := Nat.lt_floor_add_one W
    linarith
  have h : (H : ℝ) ≤ (N : ℝ) * L := (div_le_iff₀ l').mp (Nat.le_ceil _)
  refine ⟨L,N,hL,Nat.cast_le.mp (hw'.trans hh),by exact_mod_cast h,hw',?_⟩
  calc
    _ ≤ ((H : ℝ) / L + 1) * W :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by linarith)
    _ = (H : ℝ) / L * W + W := by ring
    _ ≤ (H : ℝ) / L * (2 * L) + H :=
      add_le_add (mul_le_mul_of_nonneg_left hw2 (by positivity)) hh
    _ = 3 * (H : ℝ) := by field_simp; ring

theorem side_scale {H : ℕ} {τ : ℝ}
    (hh : 1 ≤ H) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ L N : ℕ, 0 < L ∧ L ≤ H ∧ H ≤ N * L ∧
      (L : ℝ) ≤ (H : ℝ)^(1-τ) ∧ (N : ℝ) ≤ 3 * (H : ℝ)^τ := by
  have h : (1 : ℝ) ≤ H := by exact_mod_cast hh
  let W := (H : ℝ)^(1-τ)
  have hW : 1 ≤ W := Real.one_le_rpow h (by linarith)
  have hW' : W ≤ H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h (show 1 - τ ≤ 1 by linarith)
  obtain ⟨L,N,hl,hl',hn,hw,hn'⟩ := tile_scale hW hW'
  refine ⟨L,N,hl,hl',hn,hw,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
  rw [mul_assoc, show (H : ℝ)^τ * W = H by
    unfold W
    rw [← Real.rpow_add (by positivity),show τ+(1-τ) = 1 by ring,Real.rpow_one]]
  exact hn'

theorem area_scale {m H₁ H₂ L₁ L₂ : ℕ} {τ : ℝ} (hm : 2 ≤ m)
    (hs : H₁ * H₂ ≤ m) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hu : (L₁ : ℝ) ≤ (H₁ : ℝ)^(1-τ)) (hw : (L₂ : ℝ) ≤ (H₂ : ℝ)^(1-τ)) :
    (L₁ : ℝ) * L₂ * (m : ℝ)^(τ/2) < m := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m by omega
  have harea : (L₁ : ℝ) * L₂ ≤ (m : ℝ)^(1-τ) := by
    refine (mul_le_mul hu hw (by positivity) (by positivity)).trans ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) (by linarith)
  calc
    _ ≤ (m : ℝ)^(1-τ) * (m : ℝ)^(τ/2) := mul_le_mul_of_nonneg_right harea (by positivity)
    _ = (m : ℝ)^(1-τ+τ/2) := (Real.rpow_add (by positivity) _ _).symm
    _ < (m : ℝ)^(1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hm' (by linarith)
    _ = _ := Real.rpow_one _

/-- Extend a uniform small-square bound to the entire range. -/
theorem all_lengths {m H : ℕ} {K ε : ℝ} {R : Point → Prop} (hm : 2 ≤ m)
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : ∀ (L : ℕ), 1 ≤ L → L ^ 2 ≤ m →
      ∀ A B, (count A B L R : ℝ) ≤ K * (L : ℝ) ^ ε) (A B : ℤ) :
    (count A B H R : ℝ) ≤ 9 * K * (H : ℝ) ^ ε * (1 + (H : ℝ)^2 / m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast show 1 ≤ m by omega
  have hm0 : (0 : ℝ) < m := by positivity
  by_cases hb : H ^ 2 ≤ m
  · refine (hs H hH hb A B).trans ?_
    have h0 : 0 ≤ (H : ℝ) ^ 2 / m := by positivity
    have hc : 0 ≤ K * (H : ℝ)^ε := by positivity
    nlinarith [mul_nonneg hc h0]
  have hbig : (m : ℝ) ≤ (H : ℝ)^2 := by exact_mod_cast le_of_not_ge hb
  obtain ⟨L,N,hL,hl,hn,hw,hn'⟩ := tile_scale (H := H) (Real.one_le_sqrt.mpr hm1)
    (Real.sqrt_le_iff.mpr ⟨by positivity,hbig⟩)
  have hs' : (L : ℝ)^2 ≤ m := by
    exact (pow_le_pow_left₀ (by positivity) hw 2).trans (Real.sq_sqrt hm0.le).le
  have ht := tile_count (R := R) (A := A) (B := B) hL hn
    (hs L hL (by exact_mod_cast hs'))
  have hN : (N : ℝ)^2 ≤ 9 * (1 + (H : ℝ)^2 / m) := by
    have hN' := pow_le_pow_left₀ (by positivity) hn' 2
    rw [mul_pow,Real.sq_sqrt hm0.le] at hN'
    have hdiv : (N : ℝ)^2 ≤ 9 * H^2 / (m : ℝ) := by
      apply (le_div_iff₀ hm0).mpr
      nlinarith
    rw [mul_div_assoc] at hdiv
    linarith only [hdiv]
  calc
    _ ≤ _ := ht
    _ ≤ (9 * (1 + (H : ℝ)^2 / m)) * (K * (H : ℝ) ^ ε) := by
      gcongr
    _ = _ := by ring

end ModularBoxes
