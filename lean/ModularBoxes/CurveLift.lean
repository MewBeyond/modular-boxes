import ModularBoxes.DetBudget
import ModularBoxes.PowerLift
import Mathlib.Data.Nat.Prime.Int

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

variable {p k d : ℕ}

def superelliptic (k : ℕ) (f : (ZMod p)[X]) (z : Point) :=
  (z.2 : ZMod p)^k = f.eval (z.1 : ZMod p)

theorem separable_translate {f : (ZMod p)[X]} (hs : f.Separable) (A : ℤ) :
    (-translate f A).Separable := by
  have hc : IsCoprime f (derivative f) := hs
  have h := (hc.map (compRingHom (X + C (A : ZMod p)))).neg_neg
  change IsCoprime (-translate f A) (derivative (-translate f A))
  rw [map_neg,translate,taylor_apply,derivative_comp]
  simpa only [map_add,derivative_X,derivative_C,add_zero,one_mul] using h

theorem curve_bad_prime {ℓ b : ℕ} (hl : ℓ.Prime) (hk : 0 < k) (hd : 0 < d)
    {g : ℤ[X]} (hg : g.natDegree ≤ d) (z : Point)
    (hv : (ℓ : ℤ) ∣ value (powLift k b g) z) (hu : (ℓ : ℤ) ∣ du (powLift k b g) z)
    (hw : (ℓ : ℤ) ∣ dv (powLift k b g) z) : ℓ ∣ k * detBudget d g := by
  rw [pow_value] at hv
  rw [pow_du] at hu
  rw [pow_dv] at hw
  have ht := Nat.prime_iff_prime_int.mp hl
  rcases ht.dvd_or_dvd hw with h|h
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp h) _
  · have ha := (dvd_add_right (dvd_pow (ht.dvd_of_dvd_pow h) hk.ne')).mp hv
    exact dvd_mul_of_dvd_right (detBudget_contains hl hd hg z.1 ha hu) _

theorem curve_lifts {H : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hpk : ¬ p ∣ k) {f : (ZMod p)[X]} (hf : f.natDegree = d) (hs : f.Separable) :
    HasLifts p (k+d) (k+k+1+detExp d) H (superelliptic k f) := by
  intro A B L _ _ s h
  let b := (B : ZMod p).val
  let w := -translate f A
  let g := repPoly w
  have hp := (Fact.out : p.Prime)
  have hp' := hp.two_le
  have hw : w.natDegree = d := by simp [w,hf]
  have hg : g.natDegree ≤ d := by rw [show g = repPoly w from rfl,degree_rep,hw]
  have hav : ¬ p ∣ detBudget d g :=
    detBudget_avoids (by omega) hw (separable_translate hs A)
  have hpos : 0 < detBudget d g := Nat.pos_of_ne_zero (fun he => hav (he ▸ dvd_zero p))
  have hpp : 0 < k := by omega
  refine ⟨powLift k b g,p*(k*detBudget d g),powLift_ne _ _ _,pow_degree hg,?_,
    by positivity,?_,dvd_mul_right _ _,?_⟩
  · intro i j
    exact (pow_bound hp' hpp (ZMod.val_lt _).le (rep_bound w) i j).trans
      (Nat.pow_le_pow_right hp.pos (by omega))
  · have hK : k ≤ p^k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp' _)
    have hr := detBudget_le hp' (by omega) g hg (rep_bound w)
    have hc := Nat.mul_le_mul_left p (Nat.mul_le_mul hK hr)
    rw [← pow_add,← pow_succ'] at hc
    exact hc.trans (Nat.pow_le_pow_right hp.pos (by omega))
  intro z hz
  obtain ⟨hi,he⟩ := h z hz
  refine ⟨(powLift_pos k b w hi).ne',?_,?_⟩
  · rw [pow_value,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((z.2 + B : ℤ) : ZMod p)^k = f.eval ((z.1+A : ℤ) : ZMod p) at he
    simpa [b,g,w,sub_eq_add_neg] using sub_eq_zero.mpr he
  · intro ℓ hl hv hu hdv
    have hh := curve_bad_prime hl hpp (by omega) hg z hv hu hdv
    refine ⟨dvd_mul_of_dvd_right hh _,?_⟩
    intro hlp
    have h₀ := (Nat.dvd_prime hp).mp hlp |>.resolve_left hl.ne_one
    rw [h₀] at hh
    exact hav ((hp.dvd_mul.mp hh).resolve_left hpk)

end ModularBoxes
