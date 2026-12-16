import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-! Conventions for affine curves, logarithmic derivatives and integral images. -/

abbrev Point := ℤ × ℤ
abbrev Points := Finset Point
abbrev Bi (R : Type) [CommRing R] := Polynomial (Polynomial R)

/-- The coefficient of the first variable to i and the second to j. -/
def bcoeff {R : Type} [CommRing R] (F : Bi R) (i j : ℕ) : R :=
  (F.coeff j).coeff i

def DegreeLE {R : Type} [CommRing R] (F : Bi R) (d : ℕ) : Prop :=
  ∀ i j : ℕ, d < i + j → bcoeff F i j = 0

def HeightLE (F : Bi ℤ) (H : ℝ) : Prop :=
  ∀ i j, (↑(bcoeff F i j).natAbs : ℝ) ≤ H

def value (F : Bi ℤ) (z : Point) : ℤ :=
  F.evalEval z.1 z.2

def du (F : Bi ℤ) (z : Point) : ℤ :=
  (derivative (F.eval (C z.2))).eval z.1

def dv (F : Bi ℤ) (z : Point) : ℤ :=
  (derivative F).evalEval z.1 z.2

def commonFactor (F : Bi ℤ) (z : Point) : ℕ :=
  Nat.gcd (value F z).natAbs (Nat.gcd (du F z).natAbs (dv F z).natAbs)

def denominator (F : Bi ℤ) (z : Point) : ℕ :=
  (value F z).natAbs / commonFactor F z

def outsideRad (S : Finset ℕ) (a : ℤ) : ℕ :=
  ∏ p ∈ a.natAbs.primeFactors \ S, p

def PrimeBudget (S : Finset ℕ) (M : ℝ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ (↑(∏ p ∈ S, p) : ℝ) ≤ M

def InRange (U W : ℝ) (z : Point) : Prop :=
  (↑z.1.natAbs : ℝ) ≤ U ∧ (↑z.2.natAbs : ℝ) ≤ W

def Incident {R : Type} [CommRing R] (Q : Bi R) (z : Point) : Prop :=
  Q.evalEval (z.1 : R) (z.2 : R) = 0

def LargeDen (F : Bi ℤ) (S : Finset ℕ) (P ξ U W : ℝ) (z : Point) : Prop :=
  InRange U W z ∧ value F z ≠ 0 ∧
    U * W * P ^ ξ * (outsideRad S (value F z) : ℝ) < (denominator F z : ℝ)

/-- The uniform equation in Theorem 1. No bound on its coefficients. -/
def TwoDimVojtaReduction : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ B ξ : ℝ, 1 ≤ B → 0 < ξ →
  ∃ r : ℕ, ∀ P U W : ℝ, 2 ≤ P → 1 ≤ U → 1 ≤ W → U ≤ P ^ B → W ≤ P ^ B →
    ∀ (F : Bi ℤ) (S : Finset ℕ), F ≠ 0 → DegreeLE F d →
      HeightLE F (P ^ B) → PrimeBudget S (P ^ B) →
    ∃ Q : Bi ℚ, Q ≠ 0 ∧ DegreeLE Q r ∧
      ∀ z : Point, LargeDen F S P ξ U W z → Incident Q z

/-- Substitution of two integral polynomials in a plane equation. -/
def substitute (V N : ℤ[X]) (Q : Bi ℂ) : ℂ[X] :=
  Q.aevalAeval (V.map (Int.castRingHom ℂ)) (N.map (Int.castRingHom ℂ))

/-- The identity on the curve and recovery of t by a rational function.
The nonzero denominator after substitution forces a nonconstant image.
Its closure is an irreducible curve, hence a component of the given plane curve. -/
def BirationalComponent (Q : Bi ℂ) (V N : ℤ[X]) : Prop :=
  substitute V N Q = 0 ∧
  ∃ A B : Bi ℂ, substitute V N B ≠ 0 ∧
    substitute V N A = X * substitute V N B

def PolySize (V : ℤ[X]) (H : ℝ) : Prop :=
  ∀ i, (↑(V.coeff i).natAbs : ℝ) ≤ H

def param (V N : ℤ[X]) (t : ℤ) : Point := (V.eval t, N.eval t)

def CurvePiece (Q : Bi ℂ) (r : ℕ) (M : ℝ) (s : Points) : Prop :=
  s.card = 1 ∨
  ∃ (V N : ℤ[X]) (T : Finset ℤ), V.natDegree ≤ r ∧ N.natDegree ≤ r ∧
    PolySize V M ∧ PolySize N M ∧ (∀ t ∈ T, (↑t.natAbs : ℝ) ≤ M) ∧
    BirationalComponent Q V N ∧ s = T.image (param V N)

def IsPartition (s : Points) (parts : Finset Points) : Prop :=
  (↑parts : Set Points).PairwiseDisjoint id ∧
  (∀ u ∈ parts, u.Nonempty) ∧ parts.biUnion id = s

/-- Davidson–Wooley, Lemma 2.2. The height exponent precedes the choice of loss.
An affine plane equation may even have complex coefficients. -/
def CurveIntegralParametrisation : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ B : ℝ, 0 < B →
    ∃ L : ℕ, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
      ∀ P : ℝ, 2 ≤ P → ∀ Q : Bi ℂ, Q ≠ 0 → DegreeLE Q r →
      ∀ s : Points, (∀ z ∈ s, InRange (P ^ B) (P ^ B) z ∧ Incident Q z) →
      ∃ parts : Finset Points, IsPartition s parts ∧
        (parts.card : ℝ) ≤ K * P ^ η ∧ ∀ u ∈ parts, CurvePiece Q r (P ^ L) u

/-- Two independent translates of the integer interval [1,H]. -/
def InBox (A B : ℤ) (H : ℕ) (z : Point) : Prop :=
  A < z.1 ∧ z.1 ≤ A + (H : ℤ) ∧ B < z.2 ∧ z.2 ≤ B + (H : ℤ)

def interval (A : ℤ) (H : ℕ) : Finset ℤ :=
  Finset.Ioc A (A + (H : ℤ))

def box (A B : ℤ) (H : ℕ) : Points := interval A H ×ˢ interval B H

@[simp] theorem mem_box {A B : ℤ} {H : ℕ} {z : Point} :
    z ∈ box A B H ↔ InBox A B H z := by
  simp only [box, interval, Finset.mem_product, Finset.mem_Ioc, InBox, and_assoc]

open Classical in
/-- Count the actual integer pairs, retaining all translates. -/
def count (A B : ℤ) (H : ℕ) (R : Point → Prop) : ℕ :=
  ((box A B H).filter R).card

end ModularBoxes
