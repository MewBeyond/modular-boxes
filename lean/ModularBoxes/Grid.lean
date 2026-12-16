import ModularBoxes.Definitions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

open Classical in
def solutions (A B : ℤ) (H : ℕ) (R : Point → Prop) : Points :=
  (box A B H).filter R

@[simp] theorem mem_solutions {A B : ℤ} {H : ℕ} {z : Point} {R : Point → Prop} :
    z ∈ solutions A B H R ↔ InBox A B H z ∧ R z := by
  simp [solutions]

theorem count_eq (A B : ℤ) (H : ℕ) (R : Point → Prop) :
    count A B H R = (solutions A B H R).card := rfl

theorem count_subset {A B : ℤ} {H : ℕ} {R : Point → Prop} {s : Points}
    (h : ∀ z ∈ s, InBox A B H z ∧ R z) : s.card ≤ count A B H R := by
  exact Finset.card_le_card (t := solutions A B H R)
    (fun z hz => mem_solutions.mpr (h z hz))

theorem count_unit (A B : ℤ) (R : Point → Prop) : count A B 1 R ≤ 1 := by
  rw [count_eq]
  apply Finset.card_le_one.mpr
  rintro ⟨x,y⟩ hz ⟨w,t⟩ hw
  have h := (mem_solutions.mp hz).1
  have h' := (mem_solutions.mp hw).1
  simp only [InBox, Nat.cast_one] at h h'
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem tile_coordinate (A x : ℤ) (H L N : ℕ) (hL : 0 < L)
    (h : H ≤ N * L) (h₁ : A < x) (h₂ : x ≤ A + H) :
    ∃ i ∈ Finset.range N, A + ↑(i * L) < x ∧ x ≤ A + ↑(i * L) + (L : ℤ) := by
  let t := (x - A - 1).toNat
  have ht : (t : ℤ) = x - A - 1 := Int.toNat_of_nonneg (by omega)
  have ht' : t < H := by omega
  refine ⟨t / L, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (ht'.trans_le h)), ?_⟩
  have e := Nat.div_add_mod t L
  rw [Nat.mul_comm] at e
  have l := Nat.mod_lt t hL
  omega

theorem cover_cost {ι α : Type} [DecidableEq α] (I : Finset ι) (T : ι → Finset α)
    (s : Finset α) (C : ℝ) (h : ∀ z ∈ s, ∃ i ∈ I, z ∈ T i)
    (hc : ∀ i ∈ I, ((T i).card : ℝ) ≤ C) : (s.card : ℝ) ≤ I.card * C := by
  have hsub : s ⊆ I.biUnion T := fun z hz => Finset.mem_biUnion.mpr (h z hz)
  have ht := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine le_trans (Nat.cast_le.mpr ht) ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul I
    (fun i => ((T i).card : ℝ)) C hc

def LocalHits (R : Point → Prop) (A B : ℤ) (L : ℕ) (s : Points) : Prop :=
  ∀ z ∈ s, InBox 0 0 L z ∧ R (z.1+A,z.2+B)

theorem LocalHits.subset {R : Point → Prop} {A B : ℤ} {L : ℕ} {s t : Points}
    (h : LocalHits R A B L s) (ht : t ⊆ s) : LocalHits R A B L t :=
  fun z hz => h z (ht hz)

open Classical in
def rectSolutions (A B : ℤ) (H₁ H₂ : ℕ) (R : Point → Prop) : Points :=
  ((interval A H₁ ×ˢ interval B H₂).filter R)

def rectCount (A B : ℤ) (H₁ H₂ : ℕ) (R : Point → Prop) : ℕ :=
  (rectSolutions A B H₁ H₂ R).card

theorem mem_rect {A B : ℤ} {H₁ H₂ : ℕ} {z : Point} {R : Point → Prop} :
    z ∈ rectSolutions A B H₁ H₂ R ↔
    (A < z.1 ∧ z.1 ≤ A + H₁) ∧ (B < z.2 ∧ z.2 ≤ B + H₂) ∧ R z := by
  simp only [rectSolutions,Finset.mem_filter,Finset.mem_product,interval,Finset.mem_Ioc,and_assoc]

theorem tile_rect {A B : ℤ} {H₁ H₂ L₁ L₂ N₁ N₂ : ℕ} {R : Point → Prop} {C : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (h₁ : H₁ ≤ N₁ * L₁) (h₂ : H₂ ≤ N₂ * L₂)
    (hc : ∀ a b : ℤ, (rectCount a b L₁ L₂ R : ℝ) ≤ C) :
    (rectCount A B H₁ H₂ R : ℝ) ≤ (N₁ : ℝ) * N₂ * C := by
  let I := Finset.range N₁ ×ˢ Finset.range N₂
  let T (i : ℕ × ℕ) := rectSolutions (A + ↑(i.1 * L₁)) (B + ↑(i.2 * L₂)) L₁ L₂ R
  have hi : (I.card : ℝ) = (N₁ : ℝ) * N₂ := by simp [I]
  rw [rectCount,← hi]
  apply cover_cost I T
  · intro z hz
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hr⟩ := mem_rect.mp hz
    obtain ⟨i,hi,hu,hu'⟩ := tile_coordinate A z.1 _ _ _ hL₁ h₁ hx hx'
    obtain ⟨j,hj,hv,hv'⟩ := tile_coordinate B z.2 _ _ _ hL₂ h₂ hy hy'
    exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,mem_rect.mpr ⟨⟨hu,hu'⟩,⟨hv,hv'⟩,hr⟩⟩
  · intro _ _
    exact hc _ _

theorem local_rect {A B : ℤ} {L₁ L₂ L : ℕ} {R : Point → Prop} {C : ℝ}
    (hl : L₁ ≤ L) (hl' : L₂ ≤ L)
    (hc : ∀ s : Points, LocalHits R A B L s → (∀ z ∈ s, InRange L₁ L₂ z) →
      (s.card : ℝ) ≤ C) : (rectCount A B L₁ L₂ R : ℝ) ≤ C := by
  let shift (z : Point) : Point := (z.1 - A,z.2 - B)
  have hi : Function.Injective shift := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simpa [shift] using he
  rw [rectCount,← Finset.card_image_of_injective _ hi]
  apply hc
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy,hr⟩ := mem_rect.mp hw
    refine ⟨?_,by simpa [shift]⟩
    simp only [InBox,shift]
    omega
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy,_⟩ := mem_rect.mp hw
    simp only [InRange,shift,Nat.cast_le]
    omega

/-- Subdivide both sides, enlarging the final interval if necessary. -/
theorem tile_count {A B : ℤ} {H L N : ℕ} {R : Point → Prop} {C : ℝ}
    (hL : 0 < L) (h : H ≤ N * L)
    (hc : ∀ a b : ℤ, (count a b L R : ℝ) ≤ C) :
    (count A B H R : ℝ) ≤ (N : ℝ) ^ 2 * C := by
  rw [sq]
  exact tile_rect (R := R) (A := A) (B := B) hL hL h h hc

end ModularBoxes
