import ModularBoxes.Definitions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- A pointwise version of (1) using the real quotient and absolute values. -/
def EquationStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ B ξ : ℝ, 1 ≤ B → 0 < ξ →
  ∃ r : ℕ, ∀ P U W : ℝ, 2 ≤ P → 1 ≤ U → 1 ≤ W → U ≤ P ^ B → W ≤ P ^ B →
    ∀ (F : Bi ℤ) (S : Finset ℕ), F ≠ 0 →
      (∀ i j, d < i + j → (F.coeff j).coeff i = 0) →
      (∀ i j, |(((F.coeff j).coeff i : ℤ) : ℝ)| ≤ P ^ B) →
      ((∀ p ∈ S, Nat.Prime p) ∧ (↑(∏ p ∈ S, p) : ℝ) ≤ P ^ B) →
    ∃ Q : Bi ℚ, Q ≠ 0 ∧ (∀ i j, r < i + j → (Q.coeff j).coeff i = 0) ∧
      ∀ x y : ℤ, |(x : ℝ)| ≤ U → |(y : ℝ)| ≤ W → F.evalEval x y ≠ 0 →
        U * W * P ^ ξ * (↑(∏ p ∈ (F.evalEval x y).natAbs.primeFactors \ S, p) : ℝ) <
        |(↑(F.evalEval x y) : ℝ)| / (commonFactor F (x,y) : ℝ) →
        Q.evalEval (x : ℚ) (y : ℚ) = 0

theorem cast_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rw [Int.cast_natAbs, Int.cast_abs]

theorem denominator_eq (F : Bi ℤ) (z : Point) :
    (denominator F z : ℝ) = |(value F z : ℝ)| / (commonFactor F z : ℝ) := by
  unfold denominator
  rw [Nat.cast_div_charZero (show commonFactor F z ∣ _ from Nat.gcd_dvd_left _ _),
      cast_abs]

theorem reduction_interface_exact : TwoDimVojtaReduction ↔ EquationStatement := by
  simp only [TwoDimVojtaReduction, EquationStatement, HeightLE, DegreeLE, PrimeBudget,
    LargeDen, InRange, Incident, bcoeff, outsideRad, denominator_eq, cast_abs, value,
    Prod.forall, and_imp]

theorem range_finite {s : Set Point} {M : ℝ}
    (h : ∀ z ∈ s, InRange M M z) : s.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine (Set.finite_Icc ((-(n : ℤ)), -(n : ℤ)) ((n : ℤ), (n : ℤ))).subset ?_
  rintro ⟨x,y⟩ hxy
  obtain ⟨hp,hq⟩ := h (x,y) hxy
  have hx : x.natAbs < n := by exact_mod_cast lt_of_le_of_lt hp hn
  have hy : y.natAbs < n := by exact_mod_cast lt_of_le_of_lt hq hn
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  omega

/-- A version quantified over arbitrary sets of points, with exact membership
in the partition and in each polynomial image. -/
def PartitionStatement : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ B : ℝ, 0 < B →
    ∃ L : ℕ, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ P : ℝ, 2 ≤ P → ∀ Q : Bi ℂ, Q ≠ 0 → DegreeLE Q r →
      ∀ s : Set Point, (∀ z ∈ s, InRange (P ^ B) (P ^ B) z ∧ Incident Q z) →
      ∃ parts : Finset Points,
        ((↑parts : Set Points).PairwiseDisjoint id ∧ (∀ u ∈ parts, u.Nonempty) ∧
          (∀ z, (∃ u ∈ parts, z ∈ u) ↔ z ∈ s)) ∧
        (parts.card : ℝ) ≤ K * P ^ η ∧
        ∀ u ∈ parts, u.card = 1 ∨
          ∃ (V N : ℤ[X]) (T : Finset ℤ), V.natDegree ≤ r ∧ N.natDegree ≤ r ∧
           (∀ i, |(V.coeff i : ℝ)| ≤ P ^ L) ∧ (∀ i, |(N.coeff i : ℝ)| ≤ P ^ L) ∧
           (∀ t ∈ T, |(t : ℝ)| ≤ P ^ L) ∧
           (substitute V N Q = 0 ∧ ∃ A B : Bi ℂ, substitute V N B ≠ 0 ∧
             substitute V N A = X * substitute V N B) ∧
           (∀ z, z ∈ u ↔ ∃ t ∈ T, (V.eval t,N.eval t) = z)

theorem curve_interface_exact : CurveIntegralParametrisation ↔ PartitionStatement := by
  constructor
  · intro h r hr B hB
    obtain ⟨L, hL⟩ := h r hr B hB
    refine ⟨L, fun η hη => ?_⟩
    obtain ⟨K,hK,h⟩ := hL η hη
    refine ⟨K,hK,fun P hP Q hQ hdeg s hs => ?_⟩
    have f := range_finite (s := s) (M := P ^ B) (fun z hz => (hs z hz).1)
    obtain ⟨parts,hparts,hc,hp⟩ := h P hP Q hQ hdeg f.toFinset
      (fun z hz => hs z (f.mem_toFinset.mp hz))
    refine ⟨parts,⟨hparts.1,hparts.2.1,?_⟩,hc,?_⟩
    · intro z
      rw [← f.mem_toFinset, ← hparts.2.2, Finset.mem_biUnion]
      rfl
    · simpa only [CurvePiece, PolySize, cast_abs, BirationalComponent,
        Finset.ext_iff, Finset.mem_image, param] using hp
  · intro h r hr B hB
    obtain ⟨L, hL⟩ := h r hr B hB
    refine ⟨L, fun η hη => ?_⟩
    obtain ⟨K,hK,h⟩ := hL η hη
    refine ⟨K,hK,fun P hP Q hQ hdeg s hs => ?_⟩
    obtain ⟨parts,hparts,hc,hp⟩ := h P hP Q hQ hdeg s hs
    refine ⟨parts,⟨hparts.1,hparts.2.1,?_⟩,hc,?_⟩
    · ext z
      rw [Finset.mem_biUnion]
      exact hparts.2.2 z
    · simpa only [CurvePiece, PolySize, cast_abs, BirationalComponent,
        Finset.ext_iff, Finset.mem_image, param] using hp

end ModularBoxes
