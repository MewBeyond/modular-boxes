import ModularBoxes.RootDistance
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicNumbers

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {p : ℕ} [Fact p.Prime]

/-- The open ball at radius |p|^q cuts out one class modulo p^(q+1). -/
theorem padic_open (q : ℕ) (z : ℤ) :
    ‖(z : ℚ_[p])‖ < ‖(p : ℚ_[p])^q‖ ↔ (p : ℤ)^(q+1) ∣ z := by
  rw [Padic.norm_p_pow,Padic.norm_lt_pow_iff_norm_le_pow_sub_one,
    ← Padic.norm_int_le_pow_iff_dvd]
  rw [show -(q : ℤ)-1 = -((q+1 : ℕ) : ℤ) by omega]

theorem strict_padic_size {q e : ℕ} {g : ℤ[X]} (x : ℤ)
    (he : (p : ℤ)^e ∣ g.eval x)
    (hc : ¬ (p : ℤ)^e ∣ g.leadingCoeff * ((p : ℤ)^q)^g.natDegree) :
    ‖(↑(g.eval x) : ℚ_[p])‖ <
      ‖(g.leadingCoeff : ℚ_[p])‖ * ‖(p : ℚ_[p])^q‖ ^ g.natDegree := by
  have ht := lt_of_le_of_lt ((Padic.norm_int_le_pow_iff_dvd ..).mpr he)
    (lt_of_not_ge (fun h => hc ((Padic.norm_int_le_pow_iff_dvd ..).mp h)))
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,norm_mul,norm_pow] using ht

theorem padic_clustering {q e : ℕ} (g : ℤ[X]) (s : Finset ℤ)
    (hd : ∀ x ∈ s, (p : ℤ)^e ∣ g.eval x)
    (hc : ¬ (p : ℤ)^e ∣ g.leadingCoeff * ((p : ℤ)^q)^g.natDegree) :
    (s.image (fun x : ℤ => (x : ZMod (p^(q+1))))).card ≤ g.natDegree := by
  classical
  let K := ℚ_[p]
  let L := (overField K g).SplittingField
  letI : NormedField L := spectralNorm.normedField K L
  have hnorm (z : ℤ) : ‖(z : L)‖ = ‖(z : K)‖ := by
    have ht := spectralNorm_extends (K := K) (L := L) (z : K)
    rw [map_intCast] at ht
    exact ht
  have hu : IsNonarchimedean (fun x : L => ‖x‖) :=
    isNonarchimedean_spectralNorm (K := K) (L := L)
  have hs : Splits (RingHom.id L) (overField L g) := by
    have ht : Splits (algebraMap K L) (g.map (Int.castRingHom K)) :=
      SplittingField.splits (overField K g)
    rw [splits_map_iff] at ht
    change Splits (RingHom.id L) (g.map (Int.castRingHom L))
    rw [splits_map_iff]
    rwa [Subsingleton.elim ((RingHom.id L).comp (Int.castRingHom L))
      ((algebraMap K L).comp (Int.castRingHom K))]
  let R := ‖(p : K)^q‖
  have hroot : ∀ x ∈ s, ∃ z ∈ (overField L g).roots, ‖(x : L)-z‖ < R := by
    intro x hx
    apply near_root g hs _ (norm_nonneg _)
    rw [hnorm,hnorm]
    exact strict_padic_size x (hd x hx) hc
  let choose (z : L) : ℤ :=
    if h : ∃ y : ℤ, ‖(y : L)-z‖ < R then h.choose else 0
  refine le_trans ?_ ((overField L g).roots.toFinset_card_le.trans (roots_over_le L g))
  apply Finset.card_le_card_of_surjOn (fun z => (choose z : ZMod (p^(q+1))))
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z,hz,hxz⟩ := hroot x hx
  have hch : ∃ y : ℤ, ‖(y : L)-z‖ < R := ⟨x,hxz⟩
  have hzy : ‖z-(choose z : L)‖ < R := by
    rw [norm_sub_rev]
    simpa only [choose,dif_pos hch] using hch.choose_spec
  refine ⟨z,Multiset.mem_toFinset.mpr hz,?_⟩
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  rw [Nat.cast_pow,← padic_open,← hnorm]
  have ht := (hu ((x : L)-z) (z-(choose z : L))).trans_lt (max_lt hxz hzy)
  simpa only [Int.cast_sub,sub_add_sub_cancel] using ht

end ModularBoxes
