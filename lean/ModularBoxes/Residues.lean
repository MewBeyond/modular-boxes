import ModularBoxes.Reduction

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- Counting via a separating family of functions, with dependent codomains. -/
theorem card_le_codes {α : Type} (s : Finset α) (I : Finset ℕ)
    {β : ℕ → Type} [∀ p, DecidableEq (β p)] (f : ∀ p, α → β p) (C : ℕ)
    (h : ∀ p ∈ I, (s.image (f p)).card ≤ C)
    (sep : ∀ x ∈ s, ∀ y ∈ s, (∀ p ∈ I, f p x = f p y) → x = y) :
    s.card ≤ C ^ I.card := by
  classical
  let φ : s → ((p : I) → ↥(s.image (f p))) := fun x p =>
    ⟨f p x,Finset.mem_image_of_mem _ x.property⟩
  have hi : Function.Injective φ := by
    intro x y he
    apply Subtype.ext
    apply sep x x.property y y.property
    intro p hp
    exact congrArg Subtype.val (congrFun he ⟨p,hp⟩)
  have hc := Fintype.card_le_of_injective φ hi
  rw [Fintype.card_coe,Fintype.card_pi] at hc
  refine hc.trans ?_
  simp only [Fintype.card_coe]
  have ht := Finset.prod_le_pow_card (Finset.univ : Finset I)
    (fun p : I => (s.image (f p)).card) C (fun i _ => h _ i.property)
  simpa only [Finset.card_univ,Fintype.card_coe] using ht

theorem close_eq {x y A : ℤ} {H n : ℕ}
    (hx : A < x) (hx' : x ≤ A + H) (hy : A < y) (hy' : y ≤ A + H)
    (hh : H ≤ n) (h : (x : ZMod n) = y) : x = y := by
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp h
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

theorem equal_mod_squarefree {n : ℕ} (hn : Squarefree n) (x y : ℤ)
    (h : ∀ p ∈ n.primeFactors, (x : ZMod p) = y) : (x : ZMod n) = y := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  rw [Int.natCast_dvd]
  have hdiv := Finset.prod_primes_dvd (s := n.primeFactors) (y-x).natAbs
    (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
    (fun p hp => Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h p hp)))
  rwa [Nat.prod_primeFactors_of_squarefree hn] at hdiv

def residues (p : ℕ) (z : Point) : ZMod p × ZMod p := (z.1,z.2)

theorem squarefree_count {s : Points} {A B : ℤ} {H n C : ℕ}
    (hn : Squarefree n) (hh : H ≤ n) (hb : ∀ z ∈ s, InBox A B H z)
    (h : ∀ p ∈ n.primeFactors, (s.image (residues p)).card ≤ C) :
    s.card ≤ C ^ n.primeFactors.card := by
  apply card_le_codes s n.primeFactors residues C h
  intro x hx y hy he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb x hx
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hb y hy
  exact Prod.ext
    (close_eq h₁ h₂ h₅ h₆ hh (equal_mod_squarefree hn _ _
      (fun p hp => congrArg Prod.fst (he p hp))))
    (close_eq h₃ h₄ h₇ h₈ hh (equal_mod_squarefree hn _ _
      (fun p hp => congrArg Prod.snd (he p hp))))

theorem prime_count {s : Points} {A B : ℤ} {H p : ℕ}
    (hh : H ≤ p) (hb : ∀ z ∈ s, InBox A B H z) :
    (s.image (residues p)).card = s.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb x hx
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hb y hy
  exact Prod.ext (close_eq h₁ h₂ h₅ h₆ hh (congrArg Prod.fst he))
    (close_eq h₃ h₄ h₇ h₈ hh (congrArg Prod.snd he))

theorem root_image {F α : Type} [Field F] [DecidableEq α] (g : F[X])
    (hg : g ≠ 0) (f : F → α) (s : Finset α)
    (h : ∀ z ∈ s, ∃ t, g.eval t = 0 ∧ f t = z) :
    s.card ≤ g.natDegree := by
  classical
  have hs : s ⊆ g.roots.toFinset.image f := by
    intro z hz
    obtain ⟨t,ht,ht'⟩ := h z hz
    exact Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((mem_roots hg).mpr ht),ht'⟩
  exact (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (g.roots.toFinset_card_le.trans (card_roots' g)))

def red (m : ℕ) (V : ℤ[X]) : (ZMod m)[X] := V.map (Int.castRingHom (ZMod m))

theorem red_degree (m : ℕ) (V : ℤ[X]) : (red m V).natDegree ≤ V.natDegree :=
  natDegree_map_le

@[simp] theorem red_eval (m : ℕ) (V : ℤ[X]) (x : ℤ) :
    (red m V).eval (x : ZMod m) = (↑(V.eval x) : ZMod m) := by
  unfold red
  rw [eval_map]
  exact eval₂_at_apply (Int.castRingHom (ZMod m)) x

theorem parameter_residue {p : ℕ} {s : Points} {V N : ℤ[X]}
    (h : ∀ z ∈ s, ∃ t, param V N t = z)
    (z : ZMod p × ZMod p) (hz : z ∈ s.image (residues p)) :
    ∃ t : ZMod p, ((red p V).eval t,(red p N).eval t) = z := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨t,rfl⟩ := h w hw
  exact ⟨(t : ZMod p),by simp [param,residues]⟩

end ModularBoxes
