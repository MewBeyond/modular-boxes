import ModularBoxes.PadicClusters

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- Natural subtraction implements the positive part of (e-w)/N. -/
def ballExp (e w N : ℕ) := (e-w+(N-1))/N

theorem ballExp_le {N : ℕ} (hN : 0 < N) (e w q : ℕ) :
    ballExp e w N ≤ q ↔ e ≤ w + q*N := by
  rw [ballExp,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hN,Nat.succ_mul]
  omega

/-- The smallest exponent for which the leading term pays for p^e. -/
theorem ballExp_iff {N p c : ℕ} (hN : 0 < N) (hp : p.Prime) (hc : c ≠ 0)
    (e q : ℕ) :
    ballExp e (c.factorization p) N ≤ q ↔ p^e ∣ c * (p^q)^N := by
  rw [ballExp_le hN,← pow_mul,hp.pow_dvd_iff_le_factorization
    (mul_ne_zero hc (pow_ne_zero _ hp.ne_zero)),
    Nat.factorization_mul hc (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow_self hp]

def clusterExp (n : ℕ) (g : ℤ[X]) (p : ℕ) :=
  ballExp (n.factorization p) (g.leadingCoeff.natAbs.factorization p) g.natDegree

theorem cluster_local {n p : ℕ} (hp : p.Prime) (g : ℤ[X]) (hg : 0 < g.natDegree)
    (s : Finset ℤ) (h : ∀ x ∈ s, (n : ℤ) ∣ g.eval x) :
    (s.image (fun x : ℤ => (x : ZMod (p^clusterExp n g p)))).card ≤ g.natDegree := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : g ≠ 0 := by intro he; simp [he] at hg
  have hc := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  cases he : clusterExp n g p with
  | zero =>
    rw [pow_zero]
    exact (Finset.card_le_univ _).trans (by rw [ZMod.card]; exact hg)
  | succ q =>
    apply padic_clustering (e := n.factorization p)
    · intro x hx
      apply dvd_trans _ (h x hx)
      exact_mod_cast Nat.ordProj_dvd n p
    · rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow,
        Int.natAbs_pow,Int.natAbs_natCast,← ballExp_iff hg hp hc]
      unfold clusterExp at he
      omega

theorem powers_dvd {v : ℕ} (s : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (h : ∀ p ∈ s, p ^ f p ∣ v) :
    (∏ p ∈ s, p ^ f p) ∣ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hm ih =>
    rw [Finset.prod_insert hm]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p (Finset.mem_insert_self _ _))
      (ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
        (fun q hq => h q (Finset.mem_insert_of_mem hq)))
    apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.coprime_pow_primes _ _ (hp _ (Finset.mem_insert_self ..))
      (hp q (Finset.mem_insert_of_mem hq)) (fun he => hm (he ▸ hq))

def clusterMod (n : ℕ) (g : ℤ[X]) :=
  ∏ p ∈ n.primeFactors, p ^ clusterExp n g p

theorem clusterMod_pos (n : ℕ) (g : ℤ[X]) : 0 < clusterMod n g :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem cluster_dvd {n : ℕ} (hn : 0 < n) (g : ℤ[X]) (hg : 0 < g.natDegree) :
    n ∣ g.leadingCoeff.natAbs * (clusterMod n g)^g.natDegree := by
  have ht : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hn.ne'
  have hne : g ≠ 0 := by intro he; simp [he] at hg
  have hc := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne)
  conv_lhs => rw [← ht]
  apply powers_dvd _ _ (fun _ h => Nat.prime_of_mem_primeFactors h)
  intro p hp
  have hl := (ballExp_iff hg (Nat.prime_of_mem_primeFactors hp) hc
    (n.factorization p) (clusterExp n g p)).mp le_rfl
  exact hl.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hp) _))

/-- One residue code per prime power. The selected moduli need not be
    squarefree, and exponents zero cause no loss. -/
theorem cluster_classes (n : ℕ) (g : ℤ[X]) (hg : 0 < g.natDegree)
    (s : Finset ℤ) (h : ∀ x ∈ s, (n : ℤ) ∣ g.eval x) :
    (s.image (fun x : ℤ => (x : ZMod (clusterMod n g)))).card ≤
      g.natDegree ^ n.primeFactors.card := by
  let M := clusterMod n g
  let f := clusterExp n g
  have hd : ∀ p ∈ n.primeFactors, p^f p ∣ M :=
    fun _ hp => Finset.dvd_prod_of_mem (fun p => p ^ f p) hp
  apply card_le_codes _ n.primeFactors
    (fun p x => (ZMod.cast x : ZMod (p^f p))) _
  · intro p hp
    rw [Finset.image_image]
    simpa only [Function.comp_def,ZMod.cast_intCast (hd p hp),f] using
      cluster_local (Nat.prime_of_mem_primeFactors hp) g hg s h
  intro a ha b hb he
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.natCast_dvd]
  apply powers_dvd _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro p hp
  have ht := he p hp
  simp only [ZMod.cast_intCast (hd p hp),ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.natCast_dvd] at ht
  exact ht

end ModularBoxes
