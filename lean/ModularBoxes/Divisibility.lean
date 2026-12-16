import ModularBoxes.Definitions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- Budget the primes of a single nonzero integer. A prime common to the
value and both partials must be budgeted and cannot divide the modulus. -/
def SmoothHit (m R : ℕ) (F : Bi ℤ) (z : Point) : Prop :=
  value F z ≠ 0 ∧ (m : ℤ) ∣ value F z ∧
  ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ value F z → (p : ℤ) ∣ du F z →
    (p : ℤ) ∣ dv F z → p ∣ R ∧ ¬ p ∣ m

def CoeffBound (F : Bi ℤ) (M : ℕ) : Prop :=
  ∀ i j, (bcoeff F i j).natAbs ≤ M

def Lifted (m d c : ℕ) (s : Points) : Prop :=
  ∃ (F : Bi ℤ) (R : ℕ), F ≠ 0 ∧ DegreeLE F d ∧ CoeffBound F (m ^ c) ∧
    0 < R ∧ R ≤ m ^ c ∧ m ∣ R ∧ ∀ z ∈ s, SmoothHit m R F z

theorem outsideRad_pos (S : Finset ℕ) (a : ℤ) : 0 < outsideRad S a :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1).pos

theorem outsideRad_dvd (S : Finset ℕ) (a : ℤ) : outsideRad S a ∣ a.natAbs :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) Finset.sdiff_subset).trans
    (Nat.prod_primeFactors_dvd _)

theorem outsideRad_coprime {R N : ℕ} (a : ℤ) (hR : R ≠ 0)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ N → p ∣ R) :
    (outsideRad R.primeFactors a).Coprime N := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hp',hpR⟩ := Finset.mem_sdiff.mp hp
  have pp := Nat.prime_of_mem_primeFactors hp'
  exact pp.coprime_iff_not_dvd.mpr fun hd =>
    hpR (Nat.mem_primeFactors.mpr ⟨pp,h p pp hd,hR⟩)

theorem SmoothHit.certificate {m R : ℕ} {F : Bi ℤ} {z : Point}
    (h : SmoothHit m R F z) (hR : 0 < R) (hm : m ∣ R) :
    m * outsideRad R.primeFactors (value F z) ∣ denominator F z := by
  have hs (p : ℕ) (pp : Nat.Prime p) (hd : p ∣ commonFactor F z) : p ∣ R ∧ ¬ p ∣ m := by
    unfold commonFactor at hd
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hd
    exact h.2.2 p pp (Int.natCast_dvd.mpr hd.1)
      (Int.natCast_dvd.mpr hd.2.1) (Int.natCast_dvd.mpr hd.2.2)
  have hcop : Nat.Coprime m (commonFactor F z) :=
    (Nat.coprime_of_dvd fun p pp hd => (hs p pp hd).2).symm
  have hv : denominator F z * commonFactor F z = (value F z).natAbs :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc := outsideRad_coprime (value F z) hR.ne'
    (N := m) fun _ _ hd => hd.trans hm
  have hg := outsideRad_coprime (value F z) hR.ne'
    (N := commonFactor F z) fun p pp hd => (hs p pp hd).1
  apply hc.symm.mul_dvd_of_dvd_of_dvd
  · apply hcop.dvd_of_dvd_mul_right
    rw [hv]
    exact Int.natCast_dvd.mp h.2.1
  · apply hg.dvd_of_dvd_mul_right
    rw [hv]
    exact outsideRad_dvd _ _

theorem SmoothHit.large {m R : ℕ} {F : Bi ℤ} {z : Point}
    {U W ξ : ℝ} (h : SmoothHit m R F z) (hR : 0 < R) (hm : m ∣ R)
    (hz : InRange U W z) (hd : U * W * (m : ℝ) ^ ξ < m) :
    LargeDen F R.primeFactors m ξ U W z := by
  have hpos : 0 < denominator F z :=
    Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr h.1) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h.1))
  refine ⟨hz,h.1,?_⟩
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hd
    (Nat.cast_pos.mpr (outsideRad_pos _ _))) (by
      exact_mod_cast Nat.le_of_dvd hpos (h.certificate hR hm))

theorem Lifted.rect_equation (V : TwoDimVojtaReduction)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ c) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ (m : ℕ) (U W : ℝ) (s : Points), 2 ≤ m →
      1 ≤ U → 1 ≤ W → U ≤ m → W ≤ m → U * W * (m : ℝ) ^ ξ < m →
      (∀ z ∈ s, InRange U W z) → Lifted m d c s →
      ∃ Q : Bi ℂ, Q ≠ 0 ∧ DegreeLE Q r ∧ ∀ z ∈ s, Incident Q z := by
  obtain ⟨r,hr⟩ := V d hd c ξ (by exact_mod_cast hc) hξ
  refine ⟨r+1, by omega, ?_⟩
  rintro m U W s hm hu hw hu' hw' hs hz ⟨F,R,hF,hdeg,hsize,hR,hR',hmR,hh⟩
  have hu'' : U ≤ (m : ℝ) ^ (c : ℝ) := by
    refine hu'.trans ?_
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_self_pow (by omega) m
  have hw'' : W ≤ (m : ℝ) ^ (c : ℝ) := by
    refine hw'.trans ?_
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_self_pow (by omega) m
  have hF' : HeightLE F ((m : ℝ) ^ (c : ℝ)) := by
    intro i j
    rw [Real.rpow_natCast]
    exact_mod_cast hsize i j
  have hS : PrimeBudget R.primeFactors ((m : ℝ) ^ (c : ℝ)) := by
    refine ⟨fun _ h => Nat.prime_of_mem_primeFactors h, ?_⟩
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)).trans hR'
  obtain ⟨Q,hQ,hdQ,hval⟩ := hr m U W (by exact_mod_cast hm) hu hw hu'' hw''
    F R.primeFactors hF hdeg hF' hS
  let f := Rat.castHom ℂ
  refine ⟨Q.map (mapRingHom f), ?_, ?_, ?_⟩
  · have hi : Function.Injective (mapRingHom f) := map_injective f Rat.cast_injective
    intro he
    exact hQ (map_injective (mapRingHom f) hi (he.trans (Polynomial.map_zero _).symm))
  · intro i j hij
    simp only [bcoeff, coeff_map, coe_mapRingHom]
    rw [show (Q.coeff j).coeff i = 0 from hdQ i j (by omega),map_zero]
  · intro z hz'
    have hq := hval z ((hh z hz').large hR hmR (hz z hz') hs)
    unfold Incident at *
    have hq' := map_mapRingHom_evalEval f Q (z.1 : ℚ) (z.2 : ℚ)
    rw [hq,map_zero] at hq'
    simpa using hq'

end ModularBoxes
