import ModularBoxes.Hyperbola

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

def realInterval (A H : ℝ) : Finset ℤ := Finset.Ioc ⌊A⌋ ⌊A+H⌋

theorem mem_realInterval {x : ℤ} {A H : ℝ} :
    x ∈ realInterval A H ↔ A < (x : ℝ) ∧ (x : ℝ) ≤ A+H := by
  rw [realInterval,Finset.mem_Ioc,Int.floor_lt,Int.le_floor]

theorem realInterval_nat (A : ℝ) (H : ℕ) :
    realInterval A H = interval ⌊A⌋ H := by
  rw [realInterval,interval,Int.floor_add_natCast]

theorem realInterval_cover (A : ℝ) {H : ℝ} (hh : 1 ≤ H) :
    realInterval A H ⊆ interval ⌊A⌋ (2*⌊H⌋₊) := by
  intro x hx
  obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hx
  have h₁ : ⌊A+H⌋ < ⌊A⌋ + (⌊H⌋₊ : ℤ) + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one A,Nat.lt_floor_add_one H]
  have h₂ := Nat.floor_pos.mpr hh
  exact Finset.mem_Ioc.mpr ⟨hl,by omega⟩

open Classical in
def realCount (A B H : ℝ) (R : Point → Prop) : ℕ :=
  ((realInterval A H ×ˢ realInterval B H).filter R).card

theorem realCount_cover {H C : ℝ} (hh : 1 ≤ H) {R : Point → Prop} (A B : ℝ)
    (hs : ∀ a b : ℤ, (count a b ⌊H⌋₊ R : ℝ) ≤ C) :
    (realCount A B H R : ℝ) ≤ 4 * C := by
  classical
  have ht := tile_count (A := ⌊A⌋) (B := ⌊B⌋) (Nat.floor_pos.mpr hh)
    (H := 2*⌊H⌋₊) (N := 2) le_rfl hs
  norm_num at ht
  refine le_trans (Nat.cast_le.mpr ?_) ht
  apply count_subset
  intro z hz
  obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hb
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_Ioc.mp (realInterval_cover A hh hx)
  obtain ⟨hy₁,hy₂⟩ := Finset.mem_Ioc.mp (realInterval_cover B hh hy)
  exact ⟨⟨hx₁,hx₂,hy₁,hy₂⟩,hr⟩

/-- No rounding across a strict endpoint. Both shifts may be real. -/
theorem cilleruelo_garaev_real (V : TwoDimVojtaReduction)
    (D : CurveIntegralParametrisation) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) (H : ℝ), p.Prime → 1 ≤ H → H < Real.sqrt p →
      ∀ (a : ZMod p), a ≠ 0 → ∀ A B : ℝ,
        (realCount A B H (hyperbola a) : ℝ) ≤ K * H^ε := by
  obtain ⟨K,hK,h⟩ := cilleruelo_garaev V D ε hε
  refine ⟨4*K,by positivity,?_⟩
  intro p H hp hh hH a ha A B
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have ht := h p ⌊H⌋₊ hp (Nat.floor_pos.mpr hh) (hl.trans_lt hH) a ha
  rw [mul_assoc]
  exact (realCount_cover hh A B ht).trans (by gcongr)

theorem squarefree_real (V : TwoDimVojtaReduction)
    (D : CurveIntegralParametrisation) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (H : ℝ), 2 ≤ m → Squarefree m → 1 ≤ H → H ≤ m →
      ∀ (a : ZMod m), IsUnit a → ∀ A B : ℝ,
        (realCount A B H (hyperbola a) : ℝ) ≤ K * H^ε * (1 + H^2/m) := by
  obtain ⟨K,hK,h⟩ := squarefree_boxes V D ε hε
  refine ⟨4*K,by positivity,?_⟩
  intro m H hm hsq hh hH a ha A B
  have hl := Nat.floor_le (zero_le_one.trans hh)
  have ht := h m ⌊H⌋₊ hm hsq (Nat.floor_pos.mpr hh) (Nat.cast_le.mp (hl.trans hH)) a ha
  rw [mul_assoc 4 K,mul_assoc 4]
  exact (realCount_cover hh A B ht).trans (by gcongr)

end ModularBoxes
