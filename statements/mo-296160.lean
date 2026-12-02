import Mathlib

/-!
# Lifting a polynomial congruence over the field with two elements

Source: https://mathoverflow.net/questions/296160
Credit: @hcx111113242
-/

namespace OMA.S_mo_296160

def form (a b c d : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  a ^ 2 + a * b + b ^ 2 + Polynomial.X * (c ^ 2 + c * d + d ^ 2)

/-- The exponent in the lifted identity may differ from the input exponent. -/
theorem main :
    ∀ (h : Polynomial (ZMod 2)), Irreducible h → h.natDegree = 4 →
    ∀ (r l : ℕ) (a b c d : Polynomial (ZMod 2)),
      h ^ l ∣ (form a b c d - (Polynomial.X + 1) ^ r) →
      ∃ (A B C D : Polynomial (ZMod 2)) (r' : ℕ),
        form A B C D = (Polynomial.X + 1) ^ r' ∧
        Polynomial.X ∣ (A - 1) ∧ Polynomial.X ∣ B ∧
        h ^ l ∣ (A - a) ∧ h ^ l ∣ (B - b) ∧
        h ^ l ∣ (C - c) ∧ h ^ l ∣ (D - d) := by
  sorry

end OMA.S_mo_296160
