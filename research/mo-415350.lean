import OMAStatements.S_mo_415350

/-!
# MathOverflow 415350

Source: https://mathoverflow.net/questions/415350

We reduce the website's existence question to a large cube divisor of
`x³ + 1` and derive restrictions on the primes in any such divisor.
For prime quadratic cofactors we also bound the number of integral points,
using Hoshi's published classification as an explicit hypothesis.
For the original multiplier, a split prime in the witness forces its
binomial unit to have constant coordinate one only at exponents 0 and 3.
Delaunay's order-unit theorem then classifies the rational cubic remainders
that divide three times their numerator and denominator.
Independently, every possible multiplier D=x-k has a prime factor at least
seven. For such a D the equation A³+D B³=1 has at most one integral point
with B nonzero. The multiplier therefore avoids both neighbors of every cube,
and the complementary divisor t = (k³+1)/D must be a noncube at least five.
After dividing t and k²-k+1 by their gcd, their sum is a cube or nine
times a cube. In the coprime case the two branches satisfy distinct
congruences at seven and nine and yield reduced quadratic forms whose
leading coefficients are bounded in terms of t. At t=5 the problem
reduces to two simultaneous cubes, and (k+1)/5 has a prime factor
congruent to one modulo three.
-/

namespace MO415350

private theorem quadratic_order {x p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ x ^ 2 - x + 1) :
    orderOf (-(x : ZMod p)) = 3 ∧ -(x : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hle : x ≤ x ^ 2 := Nat.le_self_pow (by decide) _
  have hq := (ZMod.natCast_eq_zero_iff _ p).2 hd
  push_cast [Nat.cast_sub hle] at hq
  have hc : (-(x : ZMod p)) ^ 3 = 1 := by
    linear_combination (-(x : ZMod p) - 1) * hq
  have hne : -(x : ZMod p) ≠ 1 := by
    intro h
    have hx : (x : ZMod p) = -1 := by linear_combination -h
    rw [hx] at hq
    have h3 : (3 : ZMod p) = 0 := by
      convert hq using 1
      ring
    have hpdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 h3
    exact ((Nat.dvd_prime Nat.prime_three).1 hpdiv).elim hp.ne_one hp3
  have hnz : -(x : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hc
  exact ⟨orderOf_eq_prime hc hne, hnz⟩

/-- A prime other than three dividing `x² - x + 1` is one modulo three. -/
theorem quadratic_prime_mod_three {x p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ x ^ 2 - x + 1) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hord, hnz⟩ := quadratic_order hp hp3 hd
  have hdvd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [hord] at hdvd
  have := hp.pos
  omega

/-- None of the residue classes modulo nine is a root of the quadratic factor. -/
theorem nine_not_dvd_quadratic (x : ℕ) : ¬ 9 ∣ x ^ 2 - x + 1 := by
  intro hd
  have hq := (ZMod.natCast_eq_zero_iff _ 9).2 hd
  have hle : x ≤ x ^ 2 := Nat.le_self_pow (by decide) _
  push_cast [Nat.cast_sub hle] at hq
  have h : ∀ a : ZMod 9, a ^ 2 - a + 1 ≠ 0 := by decide
  exact h x hq

/-- The two factors of `x³ + 1` have no common divisor except divisors of three. -/
theorem common_dvd_three {x d : ℕ} (ha : d ∣ x + 1) (hb : d ∣ x ^ 2 - x + 1) : d ∣ 3 := by
  have hx := (ZMod.natCast_eq_zero_iff _ d).2 ha
  have hq := (ZMod.natCast_eq_zero_iff _ d).2 hb
  have hle : x ≤ x ^ 2 := Nat.le_self_pow (by decide) _
  push_cast [Nat.cast_sub hle] at hx hq
  apply (ZMod.natCast_eq_zero_iff 3 d).1
  change (3 : ZMod d) = 0
  linear_combination hq + (2 - (x : ZMod d)) * hx

/-- A cubic residue test relating the two factors. At a prime of the
quadratic factor other than three, the test for `3(x+1)` depends only on
the prime modulo nine. -/
theorem linear_factor_cubic_residue_test {x p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ x^2-x+1) :
    (3*((x : ZMod p)+1))^((p-1)/3) = 1 ↔ p % 9 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let n := (p-1)/3
  have hpmod := quadratic_prime_mod_three hp hp3 hd
  have hpos := hp.pos
  have hn : 3*n = p-1 := by dsimp [n]; omega
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hEven : Even n := ⟨n/2, by dsimp [n]; omega⟩
  have hr : (x : ZMod p)+1 ≠ 0 := by
    intro hz
    have hpA : p ∣ x+1 := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hz)
    exact ((Nat.dvd_prime Nat.prime_three).mp (common_dvd_three hpA hd)).elim hp.ne_one hp3
  have hq := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq
  have he : (3*((x : ZMod p)+1))*x = ((x : ZMod p)+1)^3 := by
    linear_combination (-((x : ZMod p)+1)) * hq
  have h := congrArg (· ^ n) he
  change ((3*((x : ZMod p)+1))*x)^n = (((x : ZMod p)+1)^3)^n at h
  rw [mul_pow, ← pow_mul, hn, ZMod.pow_card_sub_one_eq_one hr] at h
  change (3*((x : ZMod p)+1))^n = 1 ↔ p % 9 = 1
  calc
    _ ↔ (x : ZMod p)^n = 1 := by
      constructor
      · intro heq
        rwa [heq, one_mul] at h
      · intro heq
        rwa [heq, mul_one] at h
    _ ↔ 3 ∣ n := by
      rw [← hEven.neg_pow, ← orderOf_dvd_iff_pow_eq_one, (quadratic_order hp hp3 hd).1]
    _ ↔ _ := by dsimp [n]; omega

/-- Removing a cube from `3(x+1)` leaves the cubic residue test at any
prime other than three dividing the quadratic factor. -/
theorem cofactor_cubic_residue_test {x p c u : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hQ : p ∣ x^2-x+1) (hlin : 3*(x+1) = c*u^3) :
    (c : ZMod p)^((p-1)/3) = 1 ↔ p % 9 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : (3 : ZMod p)*((x : ZMod p)+1) = (c : ZMod p)*(u : ZMod p)^3 := by
    have h := congrArg (fun k : ℕ => (k : ZMod p)) hlin
    push_cast at h
    exact h
  have hnp3 : ¬ p ∣ 3 := fun h => ((Nat.dvd_prime Nat.prime_three).mp h).elim hp.ne_one hp3
  have h3z : (3 : ZMod p) ≠ 0 := fun h => hnp3 ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have hxz : (x : ZMod p)+1 ≠ 0 := by
    intro h
    exact hnp3 (common_dvd_three ((ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h)) hQ)
  have huz : (u : ZMod p) ≠ 0 := by
    intro h
    exact (mul_ne_zero h3z hxz) (by rw [hc, h]; simp)
  have hn : 3*((p-1)/3) = p-1 := by
    have := quadratic_prime_mod_three hp hp3 hQ
    have := hp.pos
    omega
  have htest := linear_factor_cubic_residue_test hp hp3 hQ
  rwa [hc, mul_pow, ← pow_mul, hn, ZMod.pow_card_sub_one_eq_one huz, mul_one] at htest

/-- At a prime dividing `x+1`, the quadratic cofactor has the same cubic
character as three. This tests the opposite side of the factorization. -/
theorem quadratic_cofactor_at_linear_prime {x q c v : ℕ} (hq : q.Prime)
    (hqmod : q % 3 = 1) (hqA : q ∣ x+1) (hQ : x^2-x+1 = c*v^3) :
    (c : ZMod q)^((q-1)/3) = (3 : ZMod q)^((q-1)/3) := by
  let : Fact q.Prime := ⟨hq⟩
  have hx0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqA
  push_cast at hx0
  have hx : (x : ZMod q) = -1 := by linear_combination hx0
  have h := congrArg (fun n : ℕ => (n : ZMod q)) hQ
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at h
  rw [hx] at h
  have he : (c : ZMod q)*(v : ZMod q)^3 = 3 := by linear_combination -h
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro hz
    exact ((Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp hz)).elim
      hq.ne_one (by omega)
  have hv : (v : ZMod q) ≠ 0 := by
    intro hz
    apply h3
    rw [← he, hz]
    simp
  have hn : 3*((q-1)/3) = q-1 := by have := hq.pos; omega
  have hpow := congrArg (· ^ ((q-1)/3)) he
  change ((c : ZMod q)*(v : ZMod q)^3)^((q-1)/3) = _ at hpow
  rwa [mul_pow, ← pow_mul, hn, ZMod.pow_card_sub_one_eq_one hv, mul_one] at hpow

/-- Eliminate the positive parameter `k` exactly. -/
theorem target_iff_cube_divisor : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ x y : ℕ, 2 ≤ x ∧ y ^ 3 ∣ x ^ 3 + 1 ∧ x ^ 2 < y ^ 3 := by
  constructor
  · rintro ⟨x, y, k, hx, hy, hk, hkx, he⟩
    refine ⟨x, y, by omega, ⟨x-k, by simpa [mul_comm] using he⟩, ?_⟩
    by_contra! h
    have hle := Nat.mul_le_mul (Nat.sub_le x k) h
    nlinarith
  · rintro ⟨x, y, hx, ⟨d, hd⟩, hlarge⟩
    have hy : 0 < y := by by_contra! h; simp [show y = 0 by omega] at hlarge
    have hdpos : 0 < d := by by_contra! h; simp [show d = 0 by omega] at hd
    have hdx : d < x := by
      by_contra! h
      have hle := Nat.mul_le_mul (show x ^ 2 + 1 ≤ y ^ 3 by omega) h
      nlinarith
    refine ⟨x, y, x - d, by omega, hy, by omega, by omega, ?_⟩
    simpa [show x - (x - d) = d by omega, mul_comm] using hd

private theorem large_cube {x y : ℕ} (hx : 2 ≤ x) (hd : y ^ 3 ∣ x ^ 3 + 1)
    (hlarge : x ^ 2 < y ^ 3) : 3 * (x + 1) < y ^ 3 := by
  by_contra! h
  have hx' : x ≤ 3 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right x (show 4 ≤ x by omega)]
  have hy : y ≤ 2 := by
    by_contra! hh
    have hh' : 3 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hh 3
    omega
  interval_cases x <;> interval_cases y <;> norm_num at *

private theorem extract_cubes {d : ℕ} (hd : 0 < d) :
    ∃ D s : ℕ, d = D * s^3 ∧ ∀ p : ℕ, p.Prime → ¬ p^3 ∣ D := by
  classical
  have hex : ∃ n : ℕ, ∃ s : ℕ, d = n * s^3 := ⟨d, 1, by simp⟩
  let D := Nat.find hex
  obtain ⟨s, hs⟩ : ∃ s : ℕ, d = D * s^3 := Nat.find_spec hex
  refine ⟨D, s, hs, ?_⟩
  rintro p hp ⟨t, ht⟩
  have htpos : 0 < t := by
    by_contra! hz
    simp [ht, show t = 0 by omega] at hs
    omega
  have hlt : t < D := by
    rw [ht]
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by decide : 3 ≠ 0)) htpos
  exact (Nat.find_min hex hlt) ⟨p*s, by rw [hs, ht]; ring⟩

/-- Absorbing all cubes of the original multiplier into the second cube gives
an equivalent target with a cube-free multiplier strictly between one and x. -/
theorem target_iff_cubefree_multiplier : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1 < D ∧ D < x ∧ 0 < y ∧
      (∀ p : ℕ, p.Prime → ¬ p^3 ∣ D) ∧ x^3 + 1 = D * y^3 := by
  constructor
  · rintro ⟨x, y, k, hx, hy, hk, hkx, he⟩
    have hd : 0 < x-k := by omega
    obtain ⟨D, s, hs, hfree⟩ := extract_cubes hd
    have hD : D ≠ 0 := by rintro rfl; simp at hs; omega
    have hspos : 0 < s := by
      by_contra! hz
      simp [show s = 0 by omega] at hs
      omega
    have hDx := Nat.le_of_dvd hd (show D ∣ x-k from ⟨s^3, hs⟩)
    have hE : x^3 + 1 = D * (s*y)^3 := by rw [he, hs]; ring
    have hD1 : D ≠ 1 := by
      rintro rfl
      apply fermatLastTheoremThree x 1 (s*y) hx.ne' one_ne_zero (Nat.mul_pos hspos hy).ne'
      simpa using hE
    exact ⟨D, x, s*y, by omega, by omega, Nat.mul_pos hspos hy, hfree, hE⟩
  · rintro ⟨D, x, y, hD, hDx, hy, _, he⟩
    exact ⟨x, y, x-D, by omega, hy, by omega, by omega, by simpa [show x-(x-D) = D by omega] using he⟩

/-- At a specified `x`, the cube-free part `D` of `x³+1` is its least
possible multiplier. This checks all choices of `y,k` for that `x`. -/
theorem fixed_x_iff_cubefree_part_lt {x D s : ℕ} (hn : x^3+1 = D*s^3)
    (hfree : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ D) :
    (∃ y k : ℕ, 0 < x ∧ 0 < y ∧ 0 < k ∧ k < x ∧ x^3+1 = (x-k)*y^3) ↔ D < x := by
  have hD : D ≠ 0 := by rintro rfl; simp at hn
  have hs : s ≠ 0 := by rintro rfl; simp at hn
  constructor
  · rintro ⟨y, k, _, hy, hk, _, he⟩
    have hdiv : y^3 ∣ D*s^3 := ⟨x-k, by rw [← hn, he, mul_comm]⟩
    have hys : y ∣ s := by
      apply (Nat.factorization_prime_le_iff_dvd hy.ne' hs).mp
      intro p hp
      have hsmall : D.factorization p < 3 := by
        by_contra! h
        exact hfree p hp ((hp.pow_dvd_iff_le_factorization hD).mpr h)
      have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hy.ne')
        (mul_ne_zero hD (pow_ne_zero 3 hs))).mpr hdiv p
      simp only [Nat.factorization_mul hD (pow_ne_zero 3 hs), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hval
      omega
    by_contra! hle
    have h₁ := Nat.mul_lt_mul_of_pos_right (show x-k < D by omega) (pow_pos hy 3)
    have h₂ := Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) hys) 3)
    omega
  · intro hDx
    exact ⟨s, x-D, by omega, Nat.pos_of_ne_zero hs, by omega, by omega,
      by simpa only [show x-(x-D) = D by omega] using hn⟩

private theorem cubic_factor (x : ℕ) : x^3+1 = (x+1)*(x^2-x+1) := by
  have h := Nat.sub_add_cancel (Nat.le_self_pow (by decide : 2 ≠ 0) x)
  nlinarith [congrArg (· * x) h]

private theorem remove_three (x : ℕ) :
    ∃ c r : ℕ, 0 < c ∧ c ∣ 3 ∧ x^2-x+1 = c*r ∧ ¬ 3 ∣ r := by
  by_cases h : 3 ∣ x^2-x+1
  · obtain ⟨r, hr⟩ := h
    refine ⟨3, r, by decide, by decide, hr, ?_⟩
    rintro ⟨s, hs⟩
    exact nine_not_dvd_quadratic x ⟨s, by rw [hr, hs]; ring⟩
  · exact ⟨1, _, by decide, by decide, (one_mul _).symm, h⟩

/-- The cube must draw distinct primes from the two factors of `x³ + 1`.
Each prime's cube divides its respective factor, with a possible loss of
one factor of three on the linear side. -/
theorem split_primes {x y : ℕ} (hx : 2 ≤ x) (hd : y ^ 3 ∣ x ^ 3 + 1)
    (hlarge : x ^ 2 < y ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ y ∧ q ∣ y ∧ p % 3 = 1 ∧
      p ^ 3 ∣ x ^ 2 - x + 1 ∧ q ∣ x + 1 ∧ q ^ 3 ∣ 3 * (x + 1) := by
  let A := x + 1
  let B := x ^ 2 - x + 1
  have hfac : x ^ 3 + 1 = A * B := cubic_factor x
  have hB : 0 < B := Nat.succ_pos _
  have hBa : B ≤ x ^ 2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    dsimp [B]
    omega
  have hAB := hfac ▸ hd
  have hq : ¬ (y ^ 3).Coprime A := by
    intro h
    exact (not_le_of_gt hlarge) ((Nat.le_of_dvd hB (h.dvd_of_dvd_mul_left hAB)).trans hBa)
  obtain ⟨q, hqpr, hqy, hqA⟩ := Nat.Prime.not_coprime_iff_dvd.mp hq
  obtain ⟨c, r, hc, hc_dvd, hr, h3r⟩ := remove_three x
  change B = c*r at hr
  have hc3 := Nat.le_of_dvd (by decide : 0 < 3) hc_dvd
  have hp : ¬ (y ^ 3).Coprime r := by
    intro h
    rw [hr, ← mul_assoc] at hAB
    have hle := Nat.le_of_dvd (Nat.mul_pos (show 0 < A by dsimp [A]; omega) hc)
      (h.dvd_of_dvd_mul_right hAB)
    have hbound := large_cube hx hd hlarge
    exact (not_le_of_gt hbound) (hle.trans (by dsimp [A]; nlinarith))
  obtain ⟨p, hppr, hpy, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hp
  have hpB : p ∣ B := hr ▸ dvd_mul_of_dvd_right hpr c
  have hp3 : p ≠ 3 := fun h => h3r (h ▸ hpr)
  have hpA : ¬ p ∣ A := fun h =>
    ((Nat.dvd_prime Nat.prime_three).mp (common_dvd_three h hpB)).elim hppr.ne_one hp3
  have hpy' := hppr.dvd_of_dvd_pow hpy
  have hcube : p ^ 3 ∣ A * B := (pow_dvd_pow_of_dvd hpy' 3).trans hAB
  have hqy' := hqpr.dvd_of_dvd_pow hqy
  have hqcop : q.Coprime r := by
    apply hqpr.coprime_iff_not_dvd.mpr
    intro hqr
    have hqB : q ∣ B := hr ▸ dvd_mul_of_dvd_right hqr c
    obtain hone | hthree := (Nat.dvd_prime Nat.prime_three).mp (common_dvd_three hqA hqB)
    · exact hqpr.ne_one hone
    · exact h3r (hthree ▸ hqr)
  have hqcube : q ^ 3 ∣ (A * c) * r := by
    rw [mul_assoc, ← hr]
    exact (pow_dvd_pow_of_dvd hqy' 3).trans hAB
  have hqlinear := (hqcop.pow_left 3).dvd_of_dvd_mul_right hqcube
  exact ⟨p, q, hppr, hqpr, fun h => hpA (h ▸ hqA), hpy', hqy',
    quadratic_prime_mod_three hppr hp3 hpB,
    ((hppr.coprime_iff_not_dvd.mpr hpA).pow_left 3).dvd_of_dvd_mul_left hcube, hqA,
    hqlinear.trans (by simpa [mul_comm] using Nat.mul_dvd_mul_left A hc_dvd)⟩

private theorem split_cube_of_coprime {L R y : ℕ} (hc : L.Coprime R)
    (hd : y ^ 3 ∣ L * R) :
    ∃ u v : ℕ, y = u * v ∧ u ^ 3 ∣ L ∧ v ^ 3 ∣ R := by
  have hy := (dvd_pow_self y (by decide : 3 ≠ 0)).trans hd
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  refine ⟨u, v, rfl, ?_, ?_⟩
  · exact ((hc.of_dvd_left hu).pow_left 3).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd (dvd_mul_right u v) 3).trans hd)
  · exact ((hc.symm.of_dvd_left hv).pow_left 3).dvd_of_dvd_mul_left
      ((pow_dvd_pow_of_dvd (dvd_mul_left v u) 3).trans hd)

private theorem quadratic_at_three_mul_add_two (n : ℕ) :
    (3*n+2)^2 - (3*n+2) + 1 = 3 * (3*n*(n+1)+1) := by
  have h := Nat.sub_add_cancel (Nat.le_self_pow (by decide : 2 ≠ 0) (3*n+2))
  nlinarith

private theorem ramified_divisor_mod_three {n v : ℕ}
    (hd : v ∣ 3*n*(n+1)+1) : v % 3 = 1 := by
  induction v using induction_on_primes with
  | zero => simp at hd
  | one => decide
  | prime_mul p v hp ih =>
    have hpR := dvd_trans (dvd_mul_right p v) hd
    have hp3 : p ≠ 3 := by
      rintro rfl
      rw [mul_assoc] at hpR
      omega
    have hpB : p ∣ (3*n+2)^2 - (3*n+2) + 1 := by
      rw [quadratic_at_three_mul_add_two]
      exact dvd_mul_of_dvd_right hpR 3
    rw [Nat.mul_mod, quadratic_prime_mod_three hp hp3 hpB,
      ih ((dvd_mul_left v p).trans hd)]

/-- If `x = 3n+2`, removing the factor of three from `x²-x+1` gives
`(n+1)³-n³`. Every complementary factor left after dividing this by a cube
is a noncube for `n > 0` and retains its full residue modulo nine. -/
theorem ramified_cofactor {n b v : ℕ} (hn : 0 < n)
    (h : 3*n*(n+1)+1 = b * v ^ 3) :
    (∀ w : ℕ, b ≠ w ^ 3) ∧ b % 9 = (3*n*(n+1)+1) % 9 := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  constructor
  · rintro w rfl
    have hw : w ≠ 0 := by rintro rfl; simp at h
    apply fermatLastTheoremThree n (w*v) (n+1) hn.ne' (mul_ne_zero hw hv) (by omega)
    calc
      n^3 + (w*v)^3 = n^3 + w^3*v^3 := by ring
      _ = (n+1)^3 := by rw [← h]; ring
  · have hvR : v ∣ 3*n*(n+1)+1 := h ▸ dvd_mul_of_dvd_right
        (dvd_pow_self v (by decide : 3 ≠ 0)) b
    have hv3 := ramified_divisor_mod_three hvR
    have hv9 : v ^ 3 % 9 = 1 := by
      obtain ⟨t, ht⟩ : ∃ t : ℕ, v = 3*t+1 := ⟨v/3, by omega⟩
      rw [ht, show (3*t+1)^3 = 9*(3*t^3+3*t^2+t)+1 by ring]
      simp
    rw [h, Nat.mul_mod, hv9, mul_one, Nat.mod_mod]

/-- For a possible solution with `x = 3n+2`, the part of `y` supported on
`3(x+1)` is at least four. The cases two and three would leave too small a
cofactor in the difference of consecutive cubes. -/
theorem ramified_linear_cube {n y : ℕ} (hd : y^3 ∣ (3*n+2)^3+1)
    (hlarge : (3*n+2)^2 < y^3) :
    ∃ u v : ℕ, y = u*v ∧ u^3 ∣ 9*(n+1) ∧ v^3 ∣ 3*n*(n+1)+1 ∧ 4 ≤ u := by
  have hn : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    subst n
    have := large_cube (x := 2) (by decide) hd hlarge
    have := Nat.le_of_dvd (by decide : 0 < 2^3+1) hd
    omega
  let R := 3*n*(n+1)+1
  have hc : (9*(n+1)).Coprime R := by
    have hc' : (3*(n+1)).Coprime R := by
      dsimp [R]
      rw [show 3*n*(n+1) = n*(3*(n+1)) by ring, Nat.coprime_mul_right_add_right]
      simp
    rw [show 9*(n+1) = 3*(3*(n+1)) by ring, Nat.coprime_mul_iff_left]
    exact ⟨hc'.of_dvd_left (dvd_mul_right _ _), hc'⟩
  have hfac : (3*n+2)^3+1 = (9*(n+1))*R := by dsimp [R]; ring
  obtain ⟨u, v, hy, hu, hv⟩ := split_cube_of_coprime hc (hfac ▸ hd)
  refine ⟨u, v, hy, hu, hv, ?_⟩
  obtain ⟨b, hb'⟩ := hv
  have hb : R = b*v^3 := by simpa [mul_comm] using hb'
  have hbp : 0 < b := by by_contra! h; simp [show b = 0 by omega, R] at hb
  obtain ⟨hnoncube, hmod⟩ := ramified_cofactor hn hb
  have hbound : 3*b < u^3 := by
    have hq : 3*R ≤ (3*n+2)^2 := by dsimp [R]; nlinarith
    have hlt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hq)
      (Nat.mul_lt_mul_of_pos_right hlarge hbp)
    rw [hy, mul_pow] at hlt
    apply lt_of_mul_lt_mul_right (a := R)
    calc
      (3*b)*R = (3*R)*b := by ring
      _ < (u^3*v^3)*b := hlt
      _ = u^3*R := by rw [hb]; ring
    exact Nat.zero_le R
  have hb1 : b ≠ 1 := by simpa using hnoncube 1
  have hb3 := ramified_divisor_mod_three (hb ▸ dvd_mul_right b (v^3))
  have hodd : ¬ 2 ∣ b := by
    intro he
    have htwo := ramified_divisor_mod_three (he.trans (hb ▸ dvd_mul_right b (v^3)))
    norm_num at htwo
  have hseven : 7 ≤ b := by omega
  by_contra! hsmall
  have hthree : u = 3 := by
    interval_cases u <;> norm_num at * <;> omega
  subst u
  norm_num at hu hbound
  have hn3 : 3 ∣ n+1 := by omega
  obtain ⟨s, hs⟩ := hn3
  have hres : (3*n*(n+1)+1) % 9 = 1 := by
    calc
      _ = (9*(n*s)+1) % 9 := by rw [hs]; ring_nf
      _ = 1 := by simp
  rw [hres] at hmod
  omega

/-- When three divides `x+1`, the multiplier itself has a prime divisor
congruent to one modulo three. This restriction is independent of its size. -/
theorem ramified_multiplier_prime {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x)
    (he : x^3 + 1 = d * y^3) (h3 : 3 ∣ x+1) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ p ∣ d ∧ p ∣ x^2-x+1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 3*n+2 := ⟨(x-2)/3, by omega⟩
  have hd : y^3 ∣ (3*n+2)^3+1 := ⟨d, by simpa [mul_comm] using he⟩
  have hlarge : (3*n+2)^2 < y^3 := by
    by_contra! hle
    have := Nat.mul_le_mul hdx.le hle
    nlinarith
  obtain ⟨u, v, hy, ⟨a, ha⟩, ⟨b, hb⟩, hul⟩ := ramified_linear_cube hd hlarge
  have hn : 0 < n := by
    by_contra! hz
    have hu := Nat.pow_le_pow_left hul 3
    have ha' : u^3 ∣ 9 := ⟨a, by simpa [show n = 0 by omega] using ha⟩
    have := Nat.le_of_dvd (by decide : 0 < 9) ha'
    omega
  have hB : 3*n*(n+1)+1 = b*v^3 := by simpa [mul_comm] using hb
  have hnot := (ramified_cofactor hn hB).1
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by simpa using hnot 1)
  have hpr : p ∣ 3*n*(n+1)+1 := hB ▸ dvd_mul_of_dvd_left hpb _
  have hnonzero : 0 < y := by
    by_contra! hz
    simp [show y = 0 by omega] at he
  have hdab : d = a*b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hnonzero 3)
    calc
      y^3*d = (3*n+2)^3+1 := by simpa [mul_comm] using he.symm
      _ = (9*(n+1))*(3*n*(n+1)+1) := by ring
      _ = y^3*(a*b) := by rw [ha, hb, hy]; ring
  refine ⟨p, hp, ramified_divisor_mod_three hpr, hdab ▸ dvd_mul_of_dvd_right hpb a, ?_⟩
  rw [quadratic_at_three_mul_add_two]
  exact dvd_mul_of_dvd_right hpr 3

private theorem three_dvd_linear_of_multiplier_mod_nine {x y d : ℕ}
    (he : x^3 + 1 = d * y^3) (hd : d % 9 ∈ ({0, 3, 4, 5, 6} : Finset ℕ)) :
    3 ∣ x+1 := by
  have residues : ∀ X Y D : ZMod 9, D.val ∈ ({0, 3, 4, 5, 6} : Finset ℕ) →
      X^3 + 1 = D * Y^3 → 3 ∣ X.val+1 := by decide
  have hE := congrArg (fun n : ℕ => (n : ZMod 9)) he
  push_cast at hE
  have h3 := residues x y d (by simpa only [ZMod.val_natCast] using hd) hE
  rw [ZMod.val_natCast] at h3
  omega

/-- In these five residue classes of the multiplier, reducing the original
equation modulo nine forces the branch in which three divides `x+1`. -/
theorem multiplier_prime_mod_nine {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x)
    (he : x^3 + 1 = d * y^3) (hd : d % 9 ∈ ({0, 3, 4, 5, 6} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ p ∣ d ∧ p ∣ x^2-x+1 :=
  ramified_multiplier_prime hx hdx he (three_dvd_linear_of_multiplier_mod_nine he hd)

/-- A prime multiplier congruent to five modulo nine cannot give a witness,
for any values of the two cube bases. -/
theorem no_prime_multiplier_five_mod_nine {x y q : ℕ} (hq : q.Prime)
    (h5 : q % 9 = 5) (hqx : q < x) : x^3 + 1 ≠ q * y^3 := by
  intro he
  obtain ⟨p, hp, hpmod, hpq, _⟩ :=
    multiplier_prime_mod_nine (by have := hq.two_le; omega) hqx he (by simp [h5])
  rcases (Nat.dvd_prime hq).mp hpq with hone | rfl
  · exact hp.ne_one hone
  · omega

/-- In every solution, the cube of a prime of `y` divides `x+1` itself,
including when both factors of `x³+1` are divisible by three. -/
theorem split_prime_cubes {x y : ℕ} (hx : 2 ≤ x) (hd : y^3 ∣ x^3+1)
    (hlarge : x^2 < y^3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ y ∧ q ∣ y ∧ p % 3 = 1 ∧
      p^3 ∣ x^2-x+1 ∧ q^3 ∣ x+1 := by
  obtain ⟨p, q, hp, hq, hpq, hpy, hqy, hp3, hpB, hqA, hq3A⟩ :=
    split_primes hx hd hlarge
  by_cases he : q = 3
  · subst q
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 3*n+2 := ⟨(x-2)/3, by omega⟩
    obtain ⟨u, v, hy, hu, _, hfour⟩ := ramified_linear_cube hd hlarge
    have hu' : u^3 ∣ 3*(3*n+2+1) := by convert hu using 1; ring
    have hlin : ∃ w : ℕ, w ≠ 1 ∧ w ∣ u ∧ w^3 ∣ 3*n+2+1 := by
      by_cases h3u : 3 ∣ u
      · obtain ⟨w, rfl⟩ := h3u
        obtain ⟨t, ht⟩ := hu'
        exact ⟨w, by omega, dvd_mul_left _ _, ⟨9*t, by nlinarith⟩⟩
      · have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3u).symm
        exact ⟨u, by omega, dvd_rfl, (hcop.pow_left 3).dvd_of_dvd_mul_left hu'⟩
    obtain ⟨w, hw, hwu, hwA⟩ := hlin
    obtain ⟨q, hq, hqw⟩ := Nat.exists_prime_and_dvd hw
    have hq3A := (pow_dvd_pow_of_dvd hqw 3).trans hwA
    have hqA := (dvd_pow_self q (by decide : 3 ≠ 0)).trans hq3A
    refine ⟨p, q, hp, hq, ?_, hpy, hy ▸ hqw.trans (hwu.trans (dvd_mul_right _ _)),
      hp3, hpB, hq3A⟩
    rintro rfl
    have hdiv := common_dvd_three hqA ((dvd_pow_self p (by decide : 3 ≠ 0)).trans hpB)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
    · exact hp.ne_one h
    · omega
  · have hcop := hq.coprime_iff_not_dvd.mpr (fun h =>
      ((Nat.dvd_prime Nat.prime_three).mp h).elim hq.ne_one he)
    exact ⟨p, q, hp, hq, hpq, hpy, hqy, hp3, hpB, (hcop.pow_left 3).dvd_of_dvd_mul_left hq3A⟩

private theorem quadratic_coprime_parts (x : ℕ) :
    ∃ r : ℕ, x^2-x+1 = Nat.gcd 3 (x+1) * r ∧
      ((x+1) * Nat.gcd 3 (x+1)).Coprime r ∧ ¬ 3 ∣ r := by
  obtain ⟨c, r, _, hc, hr, h3r⟩ := remove_three x
  have hcop : ((x+1)*c).Coprime r := by
    rw [Nat.coprime_mul_iff_left]
    refine ⟨Nat.coprime_of_dvd' ?_, (Nat.prime_three.coprime_iff_not_dvd.mpr h3r).of_dvd_left hc⟩
    intro p hp hpA hpr
    have hpB : p ∣ x^2-x+1 := hr ▸ dvd_mul_of_dvd_right hpr c
    rcases (Nat.dvd_prime Nat.prime_three).mp (common_dvd_three hpA hpB) with h | h
    · exact (hp.ne_one h).elim
    · exact (h3r (h ▸ hpr)).elim
  have hthree : 3 ∣ x^2-x+1 ↔ 3 ∣ x+1 := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)]
    exact (by decide : ∀ z : ZMod 3, z^2-z+1 = 0 ↔ z+1 = 0) x
  have he : Nat.gcd 3 (x+1) = c := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hc with rfl | rfl
    · apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).gcd_eq_one
      intro ha
      exact h3r (by simpa only [hr, one_mul] using hthree.mpr ha)
    · exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
        (Nat.dvd_gcd dvd_rfl (hthree.mp ⟨r, hr⟩))
  rw [he]
  exact ⟨r, hr, hcop, h3r⟩

/-- For a specified witness, the multiplier splits into coprime factors
`a*b`. Writing `e = gcd(3,x+1)`, the quadratic cofactor is exactly `e*b`,
and every prime of `b` is one modulo three. -/
theorem multiplier_factorization {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x)
    (he : x^3+1 = d*y^3) :
    ∃ a b u v : ℕ, d = a*b ∧ a.Coprime b ∧ y = u*v ∧
      (x+1)*Nat.gcd 3 (x+1) = a*u^3 ∧ x^2-x+1 = (Nat.gcd 3 (x+1)*b)*v^3 ∧
      1 < v ∧ Nat.gcd 3 (x+1)*b < u^3 ∧ ∀ p : ℕ, p.Prime → p ∣ b → p % 3 = 1 := by
  let e := Nat.gcd 3 (x+1)
  obtain ⟨r, hr, hcop, h3r⟩ := quadratic_coprime_parts x
  change x^2-x+1 = e*r at hr
  change ((x+1)*e).Coprime r at hcop
  have hypos : 0 < y := by by_contra! h; simp [show y = 0 by omega] at he
  have hd : y^3 ∣ x^3+1 := ⟨d, by simpa only [mul_comm] using he⟩
  have hlarge : x^2 < y^3 := by
    by_contra! hle
    have := Nat.mul_le_mul hdx.le hle
    nlinarith
  have hbig := large_cube hx hd hlarge
  rw [cubic_factor, hr, ← mul_assoc] at hd
  obtain ⟨u, v, hy, hu, ⟨b, hb⟩⟩ := split_cube_of_coprime hcop hd
  have hv : 1 < v := by
    have hpos : 0 < e := Nat.gcd_pos_of_pos_left _ (by decide : 0 < 3)
    have hu₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x) hpos) hu
    have hu₂ := Nat.mul_le_mul_left (x+1) (Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_left 3 (x+1)))
    rw [mul_comm 3, hy] at hbig
    by_contra! h
    have hprod : u*v ≤ u := by simpa using Nat.mul_le_mul_left u h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hprod 3).trans (hu₁.trans hu₂))) hbig
  obtain ⟨a, ha⟩ := hu
  have hal : a ∣ (x+1)*e := ha ▸ dvd_mul_left _ _
  have hbr : b ∣ r := hb ▸ dvd_mul_left _ _
  have hm : x^2-x+1 = (e*b)*v^3 := by rw [hr, hb]; ring
  have hdab : d = a*b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hypos 3)
    calc
      y^3*d = x^3+1 := by simpa only [mul_comm] using he.symm
      _ = ((x+1)*e)*r := by rw [cubic_factor, hr, mul_assoc]
      _ = y^3*(a*b) := by rw [ha, hb, hy]; ring
  refine ⟨a, b, u, v, hdab, hcop.of_dvd hal hbr, hy, by simpa only [mul_comm] using ha,
    hm, hv, ?_, ?_⟩
  · have hlt : x^2-x+1 < y^3 := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) x
      omega
    rw [hm, hy, mul_pow] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  · intro p hp hpb
    have hpr := hpb.trans hbr
    exact quadratic_prime_mod_three hp (fun h => h3r (h ▸ hpr))
      (hr ▸ dvd_mul_of_dvd_right hpr e)

/-- In the branch where three divides `x+1`, a multiplier different from
one modulo nine has a prime on each side of the coprime factorization. -/
theorem ramified_two_multiplier_primes {x y d : ℕ} (hx : 2 < x) (hdx : d < x)
    (he : x^3+1 = d*y^3) (h3 : 3 ∣ x+1) (hd9 : d % 9 ≠ 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 3 = 1 ∧ p ∣ d ∧ q ∣ d := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 3*n+2 := ⟨x/3, by omega⟩
  have hn : 0 < n := by omega
  have hg : Nat.gcd 3 (3*n+2+1) = 3 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl h3)
  obtain ⟨a, b, u, v, hd, hab, _, ha, hm, _, _, hpr⟩ :=
    multiplier_factorization hx.le hdx he
  rw [hg] at ha hm
  rw [quadratic_at_three_mul_add_two] at hm
  have hr : 3*n*(n+1)+1 = b*v^3 := by nlinarith only [hm]
  obtain ⟨hnc, hb9⟩ := ramified_cofactor hn hr
  have hb : b ≠ 1 := by simpa using hnc 1
  have ha1 : a ≠ 1 := by
    rintro rfl
    simp only [one_mul] at ha hd
    have hu : 3 ∣ u^3 := ha ▸ dvd_mul_left 3 _
    obtain ⟨s, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow hu
    have hns : n+1 = 3*s^3 := by nlinarith only [ha]
    apply hd9
    rw [hd, hb9, hns, show 3*n*(3*s^3)+1 = 9*(n*s^3)+1 by ring]
    simp
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha1
  refine ⟨p, q, hp, hq, ?_, hpr p hp hpb, hd ▸ dvd_mul_of_dvd_right hpb a,
    hd ▸ dvd_mul_of_dvd_left hqa b⟩
  rintro rfl
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hqa hpb hab

/-- A multiplier that is a power of a single prime cannot be zero, three,
four, five or six modulo nine in a solution, for any exponent. -/
theorem no_prime_power_multiplier_mod_nine {x y q j : ℕ} (hq : q.Prime)
    (hd : q^j % 9 ∈ ({0, 3, 4, 5, 6} : Finset ℕ)) (hqx : q^j < x) :
    x^3+1 ≠ q^j*y^3 := by
  intro he
  have hres : q^j % 9 = 0 ∨ q^j % 9 = 3 ∨ q^j % 9 = 4 ∨ q^j % 9 = 5 ∨ q^j % 9 = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  have hqpos : 0 < q^j := pow_pos hq.pos _
  have hx : 2 < x := by omega
  obtain ⟨p, r, hp, hr, hne, _, hpd, hrd⟩ := ramified_two_multiplier_primes hx hqx he
    (three_dvd_linear_of_multiplier_mod_nine he hd) (by omega)
  have hpeq := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hpd)).resolve_left hp.ne_one
  have hreq := ((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow hrd)).resolve_left hr.ne_one
  exact hne (hpeq.trans hreq.symm)

private theorem ramified_quadratic_mod_nine {n y d : ℕ} (he : (3*n+2)^3+1 = d*y^3)
    (hd : ¬ 9 ∣ d) : (3*n*(n+1)+1) % 9 = 1 := by
  have h9 : 9 ∣ d*y^3 := ⟨(n+1)*(3*n*(n+1)+1), by rw [← he]; ring⟩
  have h3y : 3 ∣ y := by
    by_contra hy
    have hc : Nat.Coprime 9 (y^3) := ((Nat.prime_three.coprime_iff_not_dvd.mpr hy).pow_left 2).pow_right 3
    exact hd (hc.dvd_of_dvd_mul_right h9)
  obtain ⟨t, ht⟩ := h3y
  have he' : 3*n^3+6*n^2+4*n+1 = 3*(d*t^3) := by
    rw [ht] at he
    nlinarith only [he]
  obtain ⟨w, hw⟩ : 3 ∣ n+1 := by omega
  rw [hw, show 3*n*(3*w)+1 = 9*(n*w)+1 by ring]
  simp

/-- In these four residue classes the multiplier must have a proper divisor
greater than one that is itself one modulo nine, all of whose prime divisors
are one modulo three. -/
theorem multiplier_divisor_one_mod_nine {x y d : ℕ} (hdx : d < x)
    (he : x^3+1 = d*y^3) (hd : d % 9 ∈ ({3, 4, 5, 6} : Finset ℕ)) :
    ∃ b : ℕ, 1 < b ∧ b < d ∧ b ∣ d ∧ b % 9 = 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ b → p % 3 = 1 := by
  have hres : d % 9 = 3 ∨ d % 9 = 4 ∨ d % 9 = 5 ∨ d % 9 = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  have h3 := three_dvd_linear_of_multiplier_mod_nine he (Finset.mem_insert_of_mem hd)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 3*n+2 := ⟨x/3, by omega⟩
  have hn : 0 < n := by omega
  have hg : Nat.gcd 3 (3*n+2+1) = 3 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl h3)
  obtain ⟨a, b, u, v, hdab, _, _, _, hm, _, _, hpr⟩ :=
    multiplier_factorization (by omega : 2 ≤ 3*n+2) hdx he
  rw [hg, quadratic_at_three_mul_add_two] at hm
  have hr : 3*n*(n+1)+1 = b*v^3 := by nlinarith only [hm]
  obtain ⟨hb, hb9⟩ := ramified_cofactor hn hr
  rw [ramified_quadratic_mod_nine he (by omega)] at hb9
  have hbd : b ∣ d := hdab ▸ dvd_mul_left b a
  have hle := Nat.le_of_dvd (show 0 < d by omega) hbd
  have hne : b ≠ 1 := by simpa using hb 1
  exact ⟨b, by omega, by omega, hbd, hb9, hpr⟩

/-- For a prime multiplier factor `p = 1 (mod 9)` paired with `q = 3, 4, 5
(mod 9)`, the quadratic factor tests `q` modulo `p`. In the case `q = 4
(mod 9)`, the linear factor also tests `p` modulo `q`. When
`p=1009, q=1000723`, the first residue is one and the second is 602688. -/
theorem prime_pair_cubic_residue_tests {x y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp9 : p % 9 = 1) (hq9 : q % 9 ∈ ({3, 4, 5} : Finset ℕ)) (hdx : p*q < x)
    (he : x^3+1 = (p*q)*y^3) : (q : ZMod p)^((p-1)/3) = 1 ∧
      (q % 9 = 4 → (p : ZMod q)^((q-1)/3) = 1) := by
  have hd : (p*q) % 9 = q % 9 := by rw [Nat.mul_mod, hp9, one_mul, Nat.mod_mod]
  have hres : q % 9 = 3 ∨ q % 9 = 4 ∨ q % 9 = 5 := by simpa using hq9
  have h3 := three_dvd_linear_of_multiplier_mod_nine he (by simp [hd]; omega)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = 3*n+2 := ⟨x/3, by omega⟩
  have hn : 0 < n := by omega
  have hg : Nat.gcd 3 (3*n+2+1) = 3 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl h3)
  obtain ⟨a, b, u, v, hdab, _, _, ha, hm, _, _, _⟩ :=
    multiplier_factorization (by omega : 2 ≤ 3*n+2) hdx he
  rw [hg] at ha hm
  have hr : 3*n*(n+1)+1 = b*v^3 := by
    rw [quadratic_at_three_mul_add_two] at hm
    nlinarith only [hm]
  obtain ⟨hbc, hb9⟩ := ramified_cofactor hn hr
  have hb : b ≠ 1 := by simpa using hbc 1
  rw [ramified_quadratic_mod_nine he (by omega)] at hb9
  have hnq : ¬ q ∣ b := by
    rintro ⟨s, hs⟩
    have he' : p = a*s := Nat.eq_of_mul_eq_mul_left hq.pos (by
      calc
        q*p = p*q := mul_comm _ _
        _ = a*b := hdab
        _ = q*(a*s) := by rw [hs]; ring)
    have hsp : s ∣ p := he' ▸ dvd_mul_left s a
    have hs9 : s % 9 = 1 := ((Nat.dvd_prime hp).mp hsp).elim (by rintro rfl; decide) (fun h => h ▸ hp9)
    rw [hs, Nat.mul_mod, hs9, mul_one, Nat.mod_mod] at hb9
    omega
  have hbp : b ∣ p := (hq.coprime_iff_not_dvd.mpr hnq).symm.dvd_of_dvd_mul_right
    (hdab ▸ dvd_mul_left b a)
  have hbp' := ((Nat.dvd_prime hp).mp hbp).resolve_left hb
  subst b
  have ha' : a = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [mul_comm a p] using hdab.symm)
  subst a
  have hQ : p ∣ (3*n+2)^2-(3*n+2)+1 := hm ▸ dvd_mul_of_dvd_left (dvd_mul_left p 3) _
  refine ⟨(cofactor_cubic_residue_test hp (by omega) hQ (by simpa only [mul_comm 3] using ha)).mpr hp9, ?_⟩
  intro h4
  let : Fact q.Prime := ⟨hq⟩
  have hnq3 : ¬ q ∣ 3 := fun h => ((Nat.dvd_prime Nat.prime_three).mp h).elim hq.ne_one (by omega)
  have hqA : q ∣ 3*n+2+1 := (hq.coprime_iff_not_dvd.mpr hnq3).dvd_of_dvd_mul_right
    (ha ▸ dvd_mul_right q (u^3))
  have hchar := quadratic_cofactor_at_linear_prime hq (by omega) hqA hm
  have h3z : (3 : ZMod q) ≠ 0 := fun h => hnq3 ((ZMod.natCast_eq_zero_iff 3 q).mp h)
  apply mul_left_cancel₀ (pow_ne_zero ((q-1)/3) h3z)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_one] using hchar

/-- For instance, `1000121^336` is `634` modulo `1009`, excluding the
multiplier `1009 * 1000121 = 1009122089` for all `x,y`. -/
theorem prime_pair_cubic_residue {x y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp9 : p % 9 = 1) (hq9 : q % 9 ∈ ({3, 4, 5} : Finset ℕ)) (hdx : p*q < x)
    (he : x^3+1 = (p*q)*y^3) : (q : ZMod p)^((p-1)/3) = 1 :=
  (prime_pair_cubic_residue_tests hp hq hp9 hq9 hdx he).1

/-- Choose integers `A,B` that bracket the cube root of `d` between
`A/B` and `(A+1)/B`. Every witness with `2*y² ≤ B` occurs in the ordinary
continued fraction of the rational number `A/B`, in lowest terms. -/
theorem witness_is_convergent {x y d A B : ℕ} (hx : 2 ≤ x)
    (he : x^3+1 = d*y^3) (hlo : A^3 ≤ d*B^3) (hhi : d*B^3 < (A+1)^3)
    (hbig : 2*y^2 ≤ B) :
    x.Coprime y ∧ ∃ n : ℕ, (x : ℚ)/y = ((A : ℝ)/B).convergent n := by
  have hy : 0 < y := by by_contra! h; simp [show y = 0 by omega] at he
  have hd : 0 < d := by by_contra! h; simp [show d = 0 by omega] at he
  have hxy : y ≤ x := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 3
    have h₂ : y^3 ≤ d*y^3 := Nat.le_mul_of_pos_left _ hd
    nlinarith
  have hc : x.Coprime y := by
    apply Nat.coprime_of_dvd
    intro p hp hpx hpy
    have hp0 := hpx.trans (dvd_pow_self x (by decide : 3 ≠ 0))
    have hp1 : p ∣ x^3+1 := he ▸ dvd_mul_of_dvd_right
      (hpy.trans (dvd_pow_self y (by decide : 3 ≠ 0))) d
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hp1 hp0)
  refine ⟨hc, ?_⟩
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hbig
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hyr : 0 < (y : ℝ) := by exact_mod_cast hy
  let s : ℝ := (A : ℝ)/B
  let t : ℝ := (x : ℝ)/y
  let ε : ℝ := 1/(2*(y : ℝ)^2)
  have ht : t^3+1/(y : ℝ)^3 = d := by
    dsimp [t]
    rw [div_pow, ← add_div, div_eq_iff (by positivity)]
    exact_mod_cast he
  have hs : s^3 ≤ d := by
    dsimp [s]
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hlo
  have hnext : (d : ℝ) < (s+1/(B : ℝ))^3 := by
    rw [show s+1/(B : ℝ) = ((A : ℝ)+1)/B by dsimp [s]; ring, div_pow,
      lt_div_iff₀ (by positivity)]
    exact_mod_cast hhi
  have hstep : 1/(B : ℝ) ≤ ε := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbig)
  have htlt : t < s+1/(B : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by dsimp [s]; positivity)
    have : 0 < 1/(y : ℝ)^3 := by positivity
    linarith
  have heps : 0 < ε := by dsimp [ε]; positivity
  have herr : s-t < ε := by
    rcases le_or_gt s t with h | h
    · linarith
    have ht1 : 1 ≤ t := by
      apply (le_div_iff₀ hyr).mpr
      simpa using (show (y : ℝ) ≤ x by exact_mod_cast hxy)
    have hs1 := ht1.trans h.le
    have hgap : 3*(s-t) ≤ s^3-t^3 := calc
      _ ≤ (s^2+s*t+t^2)*(s-t) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith [sq_nonneg (s-1), sq_nonneg (t-1),
          mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)]
      _ = _ := by ring
    have hprecision : 1/(y : ℝ)^3 < 3*ε := by
      dsimp [ε]
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sq_nonneg (y : ℝ))]
    linarith
  have hden : ((x : ℚ)/y).den = y := by
    have h := Rat.den_div_eq_of_coprime (a := (x : ℤ)) (b := (y : ℤ))
      (by exact_mod_cast hy) (by simpa using hc)
    exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using h)
  apply Real.exists_rat_eq_convergent
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hden]
  exact abs_lt.mpr ⟨by change -ε < s-t; linarith, herr⟩

open UniqueFactorizationMonoid in
/-- The coprime triple `1 + x³ = x³+1` from any witness has abc quality
strictly greater than `9/8`. This is the integer form of that inequality. -/
theorem witness_abc_radical {x y d : ℕ} (hdx : d < x) (he : x^3+1 = d*y^3) :
    radical (x^3*(x^3+1)) ^ 9 < (x^3+1)^8 := by
  have hx : 0 < x := by omega
  have hy : 0 < y := by by_contra! h; simp [show y = 0 by omega] at he
  have hd : 0 < d := by by_contra! h; simp [show d = 0 by omega] at he
  have hdiv : radical (x^3*(x^3+1)) ∣ x*d*y := by
    apply (exists_dvd_pow_iff_radical_dvd (by positivity)).mp
    exact ⟨3, d^2, by rw [he]; ring⟩
  have hbase : x^3*d^2 ≤ x^5 := calc
    _ ≤ x^3*x^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdx.le 2)
    _ = _ := by ring
  calc
    _ ≤ (x*d*y)^9 := Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hdiv) 9
    _ = (x^3*d^2)^3*(x^3+1)^3 := by rw [he]; ring
    _ ≤ (x^5)^3*(x^3+1)^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 3)
    _ = (x^3)^5*(x^3+1)^3 := by ring
    _ < (x^3+1)^5*(x^3+1)^3 := by gcongr; omega
    _ = _ := by ring

/-- The website's target is equivalent to finding a quadratic cofactor `m`
smaller than a cube on the linear side. This criterion also recovers a
solution from an integral point with `x²-x+1 = m v³`. -/
theorem target_iff_quadratic_cofactor : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ x m u v : ℕ, 2 ≤ x ∧ 1 < v ∧ x^2-x+1 = m*v^3 ∧
      u^3 ∣ (x+1)*Nat.gcd 3 m ∧ m < u^3 := by
  constructor
  · rintro ⟨x, y, k, _, _, hk, hkx, he⟩
    have hx : 2 ≤ x := by omega
    obtain ⟨a, b, u, v, _, _, _, ha, hm, hv, hsmall, _⟩ :=
      multiplier_factorization hx (show x-k < x by omega) he
    let e := Nat.gcd 3 (x+1)
    have hu : u^3 ∣ (x+1)*e := ⟨a, by simpa only [mul_comm] using ha⟩
    exact ⟨x, e*b, u, v, hx, hv, hm, hu.trans (Nat.mul_dvd_mul_left _
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_right e b))), hsmall⟩
  · rintro ⟨x, m, u, v, hx, _, hm, hu, hsmall⟩
    obtain ⟨d, hd⟩ := hu.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right 3 m))
    have hdlt : d < x+1 := by
      have ht := Nat.mul_lt_mul_of_pos_left hsmall (Nat.succ_pos x)
      rw [hd, mul_comm (x+1) (u^3)] at ht
      exact Nat.lt_of_mul_lt_mul_left ht
    have he : x^3+1 = (u*v)^3*d := by
      rw [cubic_factor, hm, ← mul_assoc, hd, mul_pow]
      ring
    apply target_iff_cube_divisor.mpr
    refine ⟨x, u*v, hx, ⟨d, he⟩, ?_⟩
    by_contra! hle
    have hle' := Nat.mul_le_mul hle (show d ≤ x by omega)
    nlinarith

/-- A witness has enough room for the square of the full linear factor.
The only possible obstruction to this sharper inequality is `d = x-1`;
then `d ∣ 2`, and neither of the two resulting quotients is a cube. -/
theorem linear_square_lt_witness_cube {x y d : ℕ} (hdx : d < x)
    (he : x^3+1 = d*y^3) : (x+1)^2 < y^3 := by
  have hgap : d+2 ≤ x := by
    by_contra! h
    have hsucc : x = d+1 := by omega
    subst x
    have htwo : d ∣ 2 := by
      have hdiv : d ∣ d*(d^2+3*d+3)+2 :=
        ⟨y^3, by convert he using 1; ring⟩
      exact (Nat.dvd_add_right (dvd_mul_right d _)).mp hdiv
    have hd : 0 < d := by by_contra! hn; simp [show d = 0 by omega] at he
    have hb := Nat.le_of_dvd (by decide : 0 < 2) htwo
    rcases le_or_gt y 2 with hyv | hyv
    · have := Nat.pow_le_pow_left hyv 3
      interval_cases d <;> norm_num at he <;> omega
    · have := Nat.pow_le_pow_left (show 3 ≤ y by omega) 3
      interval_cases d <;> norm_num at he <;> omega
  by_contra! h
  nlinarith only [he, Nat.mul_le_mul_right ((x+1)^2) hgap, Nat.mul_le_mul_left d h]

/-- Three times the lift of a root of `r²-r+1` from `v` to `v³`. -/
def quadraticLift (r : ℤ) : ℤ :=
  let q := r^2-r+1
  3*r+(2*r-1)*(q+q^2)

/-- A closed formula for the unique lift, also for composite `v` coprime to
three. The input root selects the same branch at each prime of `v`. -/
theorem quadratic_lift_iff {v r x : ℤ} (hc : IsCoprime v 3) (hr : v ∣ r^2-r+1) :
    (v^3 ∣ x^2-x+1 ∧ v ∣ r-x) ↔ v^3 ∣ quadraticLift r-3*x := by
  constructor
  · rintro ⟨hx, k, hk⟩
    have h : r = x+v*k := by linarith only [hk]
    rw [h]
    let q := x^2-x+1
    let s := 2*x-1
    let h := v*k
    have expand : quadraticLift (x+v*k)-3*x =
        q*(s*(1+q)+10*q*h+10*s*h^2) + h^3*(10*(2*q-1)+5*s*h+2*h^2) := by
      dsimp [quadraticLift, q, s, h]; ring
    rw [expand]
    exact dvd_add (dvd_mul_of_dvd_left hx _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right v k) 3) _)
  · rintro ⟨j, hj⟩
    obtain ⟨l, hl⟩ := hr
    constructor
    · apply (hc.pow (m := 3) (n := 2)).dvd_of_dvd_mul_left
      refine ⟨l^3*(4*(r^2-r+1)^2+5*(r^2-r+1)+10)-j*(3*x+quadraticLift r-3), ?_⟩
      calc
        _ = (r^2-r+1)^3*(4*(r^2-r+1)^2+5*(r^2-r+1)+10) -
            (quadraticLift r-3*x)*(3*x+quadraticLift r-3) := by unfold quadraticLift; ring
        _ = _ := by rw [hl, hj]; ring
    · apply hc.dvd_of_dvd_mul_left
      refine ⟨v^2*j-(2*r-1)*l*(1+(r^2-r+1)), ?_⟩
      calc
        3*(r-x) = (quadraticLift r-3*x) - (2*r-1)*(r^2-r+1)*(1+(r^2-r+1)) := by
          unfold quadraticLift; ring
        _ = _ := by rw [hj, hl]; ring

/-- Every solution is detected by a root `0 ≤ r < v` of the quadratic
modulo `v`. Its lift fixes `x` modulo `v³`, and the strict upper bound
leaves at most three positive candidates for that root. -/
theorem target_iff_lifted_roots : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ v r x u : ℕ, 1 < v ∧ r < v ∧ v.Coprime 3 ∧
      (v : ℤ) ∣ (r : ℤ)^2-r+1 ∧ (v : ℤ)^3 ∣ quadraticLift r-3*x ∧
      2 ≤ x ∧ u^3 ∣ (x+1)*Nat.gcd 3 (x+1) ∧
      (x+1)^2 < (u*v)^3 ∧ x+1 < Nat.gcd 3 (x+1)*v^3 := by
  constructor
  · rintro ⟨x, y, k, _, _, hk, hkx, he⟩
    have hx : 2 ≤ x := by omega
    have hdx : x-k < x := by omega
    obtain ⟨a, b, u, v, _, _, hy, ha, hm, hv, _, _⟩ := multiplier_factorization hx hdx he
    let e := Nat.gcd 3 (x+1)
    have hu : u^3 ∣ (x+1)*e := ⟨a, by simpa only [mul_comm] using ha⟩
    have hvq : v^3 ∣ x^2-x+1 := ⟨e*b, by simpa only [mul_comm] using hm⟩
    have hc : v.Coprime 3 := by
      apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm
      intro h
      exact nine_not_dvd_quadratic x ((by decide : 9 ∣ 3^3).trans ((pow_dvd_pow_of_dvd h 3).trans hvq))
    have hxq : (v : ℤ)^3 ∣ (x : ℤ)^2-x+1 := by
      have h : (v : ℤ)^3 ∣ ((x^2-x+1 : ℕ) : ℤ) := by exact_mod_cast hvq
      push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at h
      exact h
    let r := x%v
    have hsplit : (r : ℤ)+(v : ℤ)*(x/v : ℕ) = x := by exact_mod_cast Nat.mod_add_div x v
    have hrx : (v : ℤ) ∣ (r : ℤ)-x := ⟨-((x/v : ℕ) : ℤ), by linarith only [hsplit]⟩
    have hrq : (v : ℤ) ∣ (r : ℤ)^2-r+1 := by
      rw [show (r : ℤ)^2-r+1 = ((x : ℤ)^2-x+1) + (r-x:ℤ)*(r+x-1) by ring]
      exact dvd_add ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hxq) (dvd_mul_of_dvd_left hrx _)
    have hbig : (x+1)^2 < (u*v)^3 := hy ▸ linear_square_lt_witness_cube hdx he
    refine ⟨v, r, x, u, hv, Nat.mod_lt _ (by omega), hc, hrq,
      (quadratic_lift_iff (by exact_mod_cast hc.isCoprime) hrq).mp ⟨hxq, hrx⟩, hx, hu, hbig, ?_⟩
    have hub := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x)
      (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 3))) hu
    apply Nat.lt_of_mul_lt_mul_left (a := x+1)
    calc
      (x+1)*(x+1) = (x+1)^2 := by ring
      _ < (u*v)^3 := hbig
      _ = u^3*v^3 := mul_pow _ _ _
      _ ≤ ((x+1)*e)*v^3 := Nat.mul_le_mul_right _ hub
      _ = (x+1)*(e*v^3) := by ring
  · rintro ⟨v, r, x, u, _, _, hc, hrq, hlift, hx, hu, hbig, _⟩
    have hxq := ((quadratic_lift_iff (by exact_mod_cast hc.isCoprime) hrq).mpr hlift).1
    have hvq : v^3 ∣ x^2-x+1 := by
      have hcst : (((x^2-x+1 : ℕ) : ℤ)) = (x : ℤ)^2-x+1 := by
        push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)]
        rfl
      rw [← hcst] at hxq
      exact_mod_cast hxq
    obtain ⟨q, hq, _, _⟩ := quadratic_coprime_parts x
    have hvq' : v^3 ∣ q := ((hc.of_dvd_right (Nat.gcd_dvd_left 3 (x+1))).pow_left 3).dvd_of_dvd_mul_left
      (hq ▸ hvq)
    apply target_iff_cube_divisor.mpr
    refine ⟨x, u*v, hx, ?_, (Nat.pow_le_pow_left (Nat.le_succ x) 2).trans_lt hbig⟩
    rw [mul_pow, cubic_factor, hq, ← mul_assoc]
    exact Nat.mul_dvd_mul hu hvq'

private theorem linear_cofactor_bound {x u v : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) :
    ∃ a : ℕ, 0 < a ∧ (x+1)*Nat.gcd 3 (x+1) = u^3*a ∧
      a*(x+1) < Nat.gcd 3 (x+1)*v^3 := by
  let e := Nat.gcd 3 (x+1)
  obtain ⟨a, ha⟩ := hu
  change (x+1)*e = u^3*a at ha
  have hepos : 0 < e := Nat.gcd_pos_of_pos_left _ (by decide : 0 < 3)
  have hapos : 0 < a := by
    have hp := Nat.mul_pos (Nat.succ_pos x) hepos
    rw [ha] at hp
    exact Nat.pos_of_mul_pos_left hp
  refine ⟨a, hapos, ha, Nat.lt_of_mul_lt_mul_left (a := x+1) ?_⟩
  calc
    (x+1)*(a*(x+1)) = a*(x+1)^2 := by ring
    _ < a*(u*v)^3 := Nat.mul_lt_mul_of_pos_left hbig hapos
    _ = (u^3*a)*v^3 := by ring
    _ = (x+1)*(e*v^3) := by rw [← ha]; ring

/-- Above the first residue interval the linear factor is nine times a
cube, or eighteen times a cube. The second case has a sharper upper bound. -/
theorem large_lift_linear_factor {x u v : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) (hv : v^3 ≤ x+1) :
    ∃ w : ℕ, x+1 = 9*w^3 ∨ (x+1 = 18*w^3 ∧ 2*(x+1) < 3*v^3) := by
  let e := Nat.gcd 3 (x+1)
  obtain ⟨a, hapos, ha, hsmall⟩ := linear_cofactor_bound hu hbig
  change (x+1)*e = u^3*a at ha
  change a*(x+1) < e*v^3 at hsmall
  have hale : a < e := Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left a hv).trans_lt hsmall)
  have hg : e = 3 := ((Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (x+1))).resolve_left
    (by change e ≠ 1; omega)
  rw [hg] at ha hsmall hale
  have hud : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow
    ((Nat.prime_three.dvd_mul.mp (ha ▸ dvd_mul_left 3 (x+1))).resolve_right (by omega))
  obtain ⟨w, rfl⟩ := hud
  refine ⟨w, ?_⟩
  obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
  · left; nlinarith only [ha]
  · exact Or.inr ⟨by nlinarith only [ha], hsmall⟩

/-- The upper intervals have at most one candidate together: the large
linear factor forces `9 ∣ x+1`, and the lift fixes `x` modulo `v³`. -/
theorem large_lift_unique {v x x' : ℕ} {r : ℤ} (hc : v.Coprime 3)
    (h : (v : ℤ)^3 ∣ quadraticLift r-3*x) (h' : (v : ℤ)^3 ∣ quadraticLift r-3*x')
    (h9 : 9 ∣ x+1) (h9' : 9 ∣ x'+1) (hx : x < 3*v^3) (hx' : x' < 3*v^3) : x = x' := by
  have hi : IsCoprime (v : ℤ) 3 := by exact_mod_cast hc.isCoprime
  have hd : (v : ℤ)^3 ∣ 3*((x' : ℤ)-x) := by
    rw [show 3*((x' : ℤ)-x) = (quadraticLift r-3*x)-(quadraticLift r-3*x') by ring]
    exact dvd_sub h h'
  have hm : x ≡ x' [MOD v^3] := Nat.modEq_iff_dvd.mpr (by
    simpa using (hi.pow_left (m := 3)).dvd_of_dvd_mul_left hd)
  have hm3 : x ≡ x' [MOD 3] := by change x%3 = x'%3; omega
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (hc.symm.pow_right 3)).mp
    ⟨hm3, hm⟩).eq_of_lt_of_lt hx hx'

/-- A prime of the quadratic factor which is not one modulo nine but
at which two is a cube eliminates every lift above the first interval. -/
theorem small_lift_of_cubic_residue {x u v p : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) (hp : p.Prime) (hp3 : p ≠ 3) (hp9 : p%9 ≠ 1)
    (hQ : p ∣ x^2-x+1) (hres : (2 : ZMod p)^((p-1)/3) = 1) : x+1 < v^3 := by
  by_contra! h
  obtain ⟨w, hw | ⟨hw, _⟩⟩ := large_lift_linear_factor hu hbig h
  · have hlin : 3*(x+1) = 1*(3*w)^3 := by rw [hw]; ring
    exact hp9 ((cofactor_cubic_residue_test hp hp3 hQ hlin).mp (by simp))
  · have hlin : 3*(x+1) = 2*(3*w)^3 := by rw [hw]; ring
    exact hp9 ((cofactor_cubic_residue_test hp hp3 hQ hlin).mp hres)

/-- Two examples of the preceding obstruction apply to every multiple
of 31 or 43 as quadratic cube base, with no bound on the other primes. -/
theorem small_lift_of_31_or_43 {x u v : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) (hq : v^3 ∣ x^2-x+1) (hp : 31 ∣ v ∨ 43 ∣ v) :
    x+1 < v^3 := by
  have hv := (dvd_pow_self v (by decide : 3 ≠ 0)).trans hq
  rcases hp with h | h
  · exact small_lift_of_cubic_residue hu hbig (by decide : Nat.Prime 31) (by decide)
      (by decide) (h.trans hv) (by decide)
  · exact small_lift_of_cubic_residue hu hbig (by decide : Nat.Prime 43) (by decide)
      (by decide) (h.trans hv) (by decide)

/-- If the small positive integers are cubic residues at a quadratic
prime not one modulo nine, the first possible linear cofactor gives a
quantitative upper bound even inside the first residue interval. -/
theorem lift_bound_of_cubic_residues {x u v p H : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) (hp : p.Prime) (hp3 : p ≠ 3) (hp9 : p%9 ≠ 1)
    (hQ : p ∣ x^2-x+1) (hH : 3 < H)
    (hres : ∀ c : ℕ, 0 < c → c < H → (c : ZMod p)^((p-1)/3) = 1) :
    H*(x+1) < Nat.gcd 3 (x+1)*v^3 := by
  obtain ⟨a, hapos, ha, hsmall⟩ := linear_cofactor_bound hu hbig
  have hlow : H ≤ a := by
    by_contra! h
    have hpow := hres a hapos h
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (x+1)) with he | he
    · rw [he, mul_one] at ha
      have hlin : 3*(x+1) = (3*a)*u^3 := by rw [ha]; ring
      have hp3cube := hres 3 (by decide) hH
      apply hp9
      apply (cofactor_cubic_residue_test hp hp3 hQ hlin).mp
      simp only [Nat.cast_mul, mul_pow, hp3cube, hpow, mul_one]
    · rw [he] at ha
      have hlin : 3*(x+1) = a*u^3 := by simpa only [mul_comm] using ha
      exact hp9 ((cofactor_cubic_residue_test hp hp3 hQ hlin).mp hpow)
  exact (Nat.mul_le_mul_right _ hlow).trans_lt hsmall

/-- The prime 360007 is seven modulo nine. Every integer from 1 through
22 is a cubic residue, giving a uniform bound for every quadratic cube
base divisible by this prime. -/
theorem lift_bound_at_360007 {x u v : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hbig : (x+1)^2 < (u*v)^3) (hq : v^3 ∣ x^2-x+1) (hp : 360007 ∣ v) :
    23*(x+1) < Nat.gcd 3 (x+1)*v^3 := by
  apply lift_bound_of_cubic_residues hu hbig (by norm_num1 : Nat.Prime 360007)
    (by decide) (by decide) (hp.trans ((dvd_pow_self v (by decide : 3 ≠ 0)).trans hq)) (by decide)
  intro c hc hlt
  change (c : ZMod 360007)^120002 = 1
  interval_cases c <;> reduce_mod_char

/-- Homogenization of the quadratic factor after putting
`e*(x+1) = a*u³`. At `t=1` its value is `e²*(x²-x+1)`. -/
def linearSextic (a e w t : ℤ) : ℤ :=
  (a*w^3)^2-3*(a*w^3)*(e*t^3)+3*(e*t^3)^2

theorem linearSextic_pos (a w : ℤ) {e t : ℤ} (he : 0 < e) (ht : 0 < t) :
    0 < linearSextic a e w t := by
  have : 0 < 3*(e*t^3)^2 := by positivity
  dsimp [linearSextic]
  nlinarith only [this, sq_nonneg (2*a*w^3-3*e*t^3)]

private theorem linearSextic_eq {a e u x : ℤ} (h : a*u^3 = e*(x+1)) :
    linearSextic a e u 1 = e^2*(x^2-x+1) := by unfold linearSextic; rw [h]; ring

private theorem linear_cube_size_iff {a e u v n : ℕ} (he : 0 < e) (hu : 0 < u)
    (hn : e*n = a*u^3) : n^2 < (u*v)^3 ↔ a^2*u^3 < e^2*v^3 := by
  have h₁ : e^2*n^2 = (a^2*u^3)*u^3 := by
    calc
      _ = (e*n)^2 := by ring
      _ = _ := by rw [hn]; ring
  calc
    _ ↔ e^2*n^2 < e^2*(u*v)^3 := (Nat.mul_lt_mul_left (pow_pos he 2)).symm
    _ ↔ _ := by rw [h₁, show e^2*(u*v)^3 = (e^2*v^3)*u^3 by ring,
      Nat.mul_lt_mul_right (pow_pos hu 3)]

/-- Eliminate `x` using the cube on the linear side. For each admissible
tuple the original numerator is recovered as `x = a*u³/e-1`. -/
theorem target_iff_linear_sextic : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ e a u v : ℕ, (e = 1 ∨ e = 3) ∧ 0 < a ∧ 0 < u ∧ 1 < v ∧
      e ∣ a*u^3 ∧ 3*e ≤ a*u^3 ∧ ((e : ℤ)*v)^3 ∣ linearSextic a e u 1 ∧
      a^2*u^3 < e^2*v^3 := by
  constructor
  · rintro ⟨x, y, k, _, _, hk, hkx, heq⟩
    have hx : 2 ≤ x := by omega
    have hd : x-k < x := by omega
    let e := Nat.gcd 3 (x+1)
    obtain ⟨a, b, u, v, _, _, hy, ha, hq, hv, _, _⟩ := multiplier_factorization hx hd heq
    have hl : e*(x+1) = a*u^3 := by simpa only [mul_comm e] using ha
    have he : 0 < e := Nat.gcd_pos_of_pos_left _ (by decide : 0 < 3)
    have hpos : 0 < a*u^3 := hl ▸ Nat.mul_pos he (Nat.succ_pos x)
    have hu : 0 < u := by by_contra! hz; simp [show u = 0 by omega] at hpos
    have hlz : (a : ℤ)*u^3 = e*(x+1) := by exact_mod_cast hl.symm
    have hqz := congrArg (fun z : ℕ => (z : ℤ)) hq
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hqz
    change (x : ℤ)^2-x+1 = (e*b:ℤ)*v^3 at hqz
    refine ⟨e, a, u, v, (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (x+1)),
      Nat.pos_of_mul_pos_right hpos, hu, hv, ⟨x+1, hl.symm⟩, ?_,
      ⟨(b : ℤ), by rw [linearSextic_eq hlz, hqz]; ring⟩, ?_⟩
    · rw [← hl, mul_comm 3]
      exact Nat.mul_le_mul_left e (by omega)
    · exact (linear_cube_size_iff he hu hl).mp (hy ▸ linear_square_lt_witness_cube hd heq)
  · rintro ⟨e, a, u, v, he, _, hu, _, ⟨n, hn⟩, hlow, hS, hsize⟩
    have hepos : 0 < e := by omega
    have hn3 : 3 ≤ n := by
      rw [hn, mul_comm 3] at hlow
      exact Nat.le_of_mul_le_mul_left hlow hepos
    let x := n-1
    have hnx : n = x+1 := by dsimp [x]; omega
    rw [hnx] at hn
    have hz : (a : ℤ)*u^3 = e*(x+1) := by exact_mod_cast hn
    rw [linearSextic_eq hz] at hS
    have hQcast : ((x^2-x+1 : ℕ) : ℤ) = (x : ℤ)^2-x+1 := by
      push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)]; rfl
    rw [← hQcast] at hS
    have hdiv : (e*v)^3 ∣ e^2*(x^2-x+1) := by exact_mod_cast hS
    rw [show (e*v)^3 = e^2*(e*v^3) by ring] at hdiv
    obtain ⟨b, hb⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hepos 2) hdiv
    have hprod : x^3+1 = (u*v)^3*(a*b) := by
      calc
        _ = (x+1)*((e*v^3)*b) := by rw [cubic_factor, hb]
        _ = (e*(x+1))*v^3*b := by ring
        _ = _ := by rw [← hn]; ring
    have hbig := (linear_cube_size_iff hepos hu hn.symm).mpr hsize
    exact target_iff_cube_divisor.mpr ⟨x, u*v, by omega, ⟨a*b, hprod⟩,
      (Nat.pow_le_pow_left (Nat.le_succ x) 2).trans_lt hbig⟩

/-- For a fixed rational slope `s/t` and determinant `g = t*u-s*v`,
the base `v` divides a positive integer independent of `v`. The second
congruence retains all terms of the sextic modulo `v³`. -/
theorem sextic_slope_divisors {a e u v s t g : ℤ} (h : v^3 ∣ linearSextic a e u 1)
    (hg : t*u = g+s*v) :
    v ∣ linearSextic a e g t ∧ v^3 ∣ linearSextic a e g t +
      s*v*(6*a^2*g^5-9*a*e*t^3*g^2) + (s*v)^2*(15*a^2*g^4-9*a*e*t^3*g) := by
  let B := 6*a^2*g^5-9*a*e*t^3*g^2
  let C := 15*a^2*g^4-9*a*e*t^3*g
  let D := s^3*(20*a^2*g^3-3*a*e*t^3) + 15*a^2*g^2*s^4*v +
    6*a^2*g*s^5*v^2 + a^2*s^6*v^3
  have hT : t^6*linearSextic a e u 1 = linearSextic a e g t + s*v*B + (s*v)^2*C + v^3*D := by
    calc
      _ = linearSextic a e (t*u) t := by unfold linearSextic; ring
      _ = _ := by rw [hg]; dsimp [linearSextic, B, C, D]; ring
  have hR : v^3 ∣ linearSextic a e g t + s*v*B + (s*v)^2*C := by
    refine (dvd_add_left (dvd_mul_right (v^3) D)).mp ?_
    rw [← hT]
    exact dvd_mul_of_dvd_right h _
  refine ⟨?_, hR⟩
  have h₁ := (dvd_pow_self v (by decide : 3 ≠ 0)).trans hR
  obtain ⟨z, hz⟩ := h₁
  exact ⟨z-s*B-s^2*v*C, by linear_combination hz⟩

/-- If `s*v ≤ 2*t*u`, the size condition bounds `a` independently of
`u,v`. In the complementary range `s*v < 2*|t*u-s*v|`. -/
theorem slope_cofactor_bound {a e u v s t : ℕ} (ht : 0 < t)
    (hsize : a^2*u^3 < e^2*v^3) (hnear : s*v ≤ 2*t*u) :
    a^2*s^3 < 8*e^2*t^3 := by
  apply Nat.lt_of_mul_lt_mul_right (a := v^3)
  calc
    a^2*s^3*v^3 = a^2*(s*v)^3 := by ring
    _ ≤ a^2*(2*t*u)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnear 3)
    _ = (8*t^3)*(a^2*u^3) := by ring
    _ < (8*t^3)*(e^2*v^3) := Nat.mul_lt_mul_of_pos_left hsize (by positivity)
    _ = (8*e^2*t^3)*v^3 := by ring

private theorem slope_truncation_pos {a c g z : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hz : 0 ≤ z) (hg : g ≤ 0 ∨ (0 ≤ g ∧ 2*c ≤ a*g^3)) :
    0 < (a*g^3)^2-3*(a*g^3)*c+3*c^2 + z*(6*a^2*g^5-9*a*c*g^2) +
      z^2*(15*a^2*g^4-9*a*c*g) := by
  rcases hg with h | ⟨h, hlarge⟩
  · have h₁ : 0 ≤ a^2*g^4*((g+3*z)^2+6*z^2) := by positivity
    have hn : 0 ≤ -g := by omega
    have h₂ : 0 ≤ 3*a*c*(-g)*((2*g+3*z)^2+3*z^2) := by positivity
    nlinarith only [h₁, h₂, sq_pos_of_pos hc]
  · have h₀ : 0 < (a*g^3)^2-3*(a*g^3)*c+3*c^2 := by
      nlinarith only [sq_nonneg (2*a*g^3-3*c), sq_pos_of_pos hc]
    have hb : 0 ≤ 2*(a*g^3)-3*c := by omega
    have hd : 0 ≤ 5*(a*g^3)-3*c := by omega
    have h₁ := mul_nonneg (show 0 ≤ z*(3*a*g^2) by positivity) hb
    have h₂ := mul_nonneg (show 0 ≤ z^2*(3*a*g) by positivity) hd
    nlinarith only [h₀, h₁, h₂]

/-- For a fixed rational slope `s/t`, the cube divisibility forces a
fourth-power lower bound on the size of the determinant `g = t*u-s*v`.
The constant is explicit and there is no cutoff on either cube base. -/
theorem sextic_slope_gap {a e u v s t g : ℤ} (ha : 0 < a) (he : 0 < e)
    (hv : 0 < v) (hs : 0 ≤ s) (ht : 0 < t)
    (hdiv : v^3 ∣ linearSextic a e u 1) (hg : t*u = g+s*v) :
    let c := e*t^3
    v ≤ (1+s+s^2)*(15*a^2+9*a*c+3*c^2)*(|g|+1)^4 := by
  let c := e*t^3
  let H := |g|+1
  let M := 15*a^2+9*a*c+3*c^2
  change v ≤ (1+s+s^2)*M*H^4
  have hc : 0 < c := by dsimp [c]; positivity
  have hH : 1 ≤ H := by dsimp [H]; linarith [abs_nonneg g]
  have hM : 0 < M := by dsimp [M]; positivity
  have hS : 1 ≤ 1+s+s^2 := by linarith [sq_nonneg s]
  have hsmallM : M ≤ (1+s+s^2)*M*H^4 := by
    calc
      M = 1*M*1 := by ring
      _ ≤ (1+s+s^2)*M*H^4 := by gcongr; exact one_le_pow₀ hH
  obtain ⟨hfirst, hraw⟩ := sextic_slope_divisors hdiv hg
  have hthird : v^3 ∣ linearSextic a e g t + s*v*(6*a^2*g^5-9*a*c*g^2) +
      (s*v)^2*(15*a^2*g^4-9*a*c*g) := by simpa only [c, mul_assoc] using hraw
  by_cases hcase : g ≤ 0 ∨ (0 ≤ g ∧ 2*c ≤ a*g^3)
  · by_cases hhv : H ≤ v
    · have powerBound (b : ℤ) (hb : 0 ≤ b) (n k : ℕ) (hk : n ≤ k) :
          -(b*H^k) ≤ b*g^n ∧ b*g^n ≤ b*H^k := by
        apply abs_le.mp
        rw [abs_mul, abs_of_nonneg hb, abs_pow]
        apply mul_le_mul_of_nonneg_left _ hb
        exact (pow_le_pow_left₀ (abs_nonneg g) (show |g| ≤ H by dsimp [H]; omega) n).trans
          (pow_le_pow_right₀ hH hk)
      have bound₀ : linearSextic a e g t ≤ M*H^6 := by
        change (a*g^3)^2-3*(a*g^3)*c+3*c^2 ≤ (15*a^2+9*a*c+3*c^2)*H^6
        have hcoef : a^2+3*a*c+3*c^2 ≤ 15*a^2+9*a*c+3*c^2 := by
          nlinarith only [sq_nonneg a, mul_pos ha hc]
        nlinarith only [(powerBound (a^2) (by positivity) 6 6 (by decide)).2,
          (powerBound (3*a*c) (by positivity) 3 6 (by decide)).1,
          (powerBound (3*c^2) (by positivity) 0 6 (by decide)).2,
          mul_le_mul_of_nonneg_right hcoef (show 0 ≤ H^6 by positivity)]
      have bound₁ : 6*a^2*g^5-9*a*c*g^2 ≤ M*H^5 := by
        dsimp only [M]
        have hcoef : 6*a^2+9*a*c ≤ 15*a^2+9*a*c+3*c^2 := by
          nlinarith only [sq_nonneg a, sq_nonneg c]
        nlinarith only [(powerBound (6*a^2) (by positivity) 5 5 (by decide)).2,
          (powerBound (9*a*c) (by positivity) 2 5 (by decide)).1,
          mul_le_mul_of_nonneg_right hcoef (show 0 ≤ H^5 by positivity)]
      have bound₂ : 15*a^2*g^4-9*a*c*g ≤ M*H^4 := by
        dsimp only [M]
        nlinarith only [(powerBound (15*a^2) (by positivity) 4 4 (by decide)).2,
          (powerBound (9*a*c) (by positivity) 1 4 (by decide)).1,
          mul_nonneg (sq_nonneg c) (show 0 ≤ H^4 by positivity)]
      have hpos := slope_truncation_pos ha hc (mul_nonneg hs hv.le) hcase
      change 0 < linearSextic a e g t + s*v*(6*a^2*g^5-9*a*c*g^2) +
        (s*v)^2*(15*a^2*g^4-9*a*c*g) at hpos
      have hlow := Int.le_of_dvd hpos hthird
      have h₀ : M*H^6 ≤ M*H^4*v^2 := by
        rw [show M*H^6 = M*H^4*H^2 by ring]; gcongr
      have h₁ : M*H^5 ≤ M*H^4*v := by
        rw [show M*H^5 = M*H^4*H by ring]; gcongr
      apply le_of_mul_le_mul_right (a := v^2) _ (by positivity)
      nlinarith only [hlow, bound₀.trans h₀,
        mul_le_mul_of_nonneg_left (bound₁.trans h₁) (mul_nonneg hs hv.le),
        mul_le_mul_of_nonneg_left bound₂ (sq_nonneg (s*v))]
    · have hvH : v ≤ H := by omega
      calc
        v ≤ H := hvH
        _ ≤ H^4 := by simpa using pow_le_pow_right₀ hH (by decide : 1 ≤ 4)
        _ = 1*1*H^4 := by ring
        _ ≤ (1+s+s^2)*M*H^4 := by gcongr; omega
  · have hsg : 0 ≤ g := by by_contra! hn; exact hcase (Or.inl hn.le)
    have hU : a*g^3 ≤ 3*c := by by_contra! h; exact hcase (Or.inr ⟨hsg, by omega⟩)
    have bound := mul_nonneg (show 0 ≤ a*g^3 by positivity) (sub_nonneg.mpr hU)
    apply (Int.le_of_dvd (linearSextic_pos a g he ht) hfirst).trans
    apply le_trans _ hsmallM
    change (a*g^3)^2-3*(a*g^3)*c+3*c^2 ≤ 15*a^2+9*a*c+3*c^2
    nlinarith only [bound, sq_nonneg a, mul_pos ha hc]

/-- For a positive slope the website's size condition removes the
dependence of the fourth-power bound on both cofactors. -/
theorem witness_ratio_gap {a e u v s t : ℕ} {g : ℤ}
    (ha : 0 < a) (he : 0 < e) (he3 : e ≤ 3) (hv : 0 < v)
    (hs : 0 < s) (ht : 0 < t) (hsize : a^2*u^3 < e^2*v^3)
    (hdiv : (v : ℤ)^3 ∣ linearSextic a e u 1) (hg : (t : ℤ)*u = g+s*v) :
    (v : ℤ) ≤ 1485*(1+(s : ℤ)+s^2)*t^6*(|g|+1)^4 := by
  have hH : 1 ≤ |g|+1 := by linarith [abs_nonneg g]
  have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hS : 1 ≤ 1+(s : ℤ)+s^2 := by linarith [sq_nonneg (s : ℤ)]
  by_cases hnear : s*v ≤ 2*t*u
  · have hcoef := slope_cofactor_bound ht hsize hnear
    have h₁ : a^2 ≤ 72*t^3 := by
      calc
        a^2 = a^2*1 := by simp
        _ ≤ a^2*s^3 := Nat.mul_le_mul_left _ (one_le_pow₀ hs)
        _ ≤ 8*e^2*t^3 := hcoef.le
        _ ≤ 8*3^2*t^3 := by gcongr
        _ = _ := by ring
    have h₂ : a ≤ 9*t^3 := by
      apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
      calc
        a^2 ≤ 72*t^3 := h₁
        _ ≤ 81*t^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
        _ = _ := by ring
    have hA : (a : ℤ) ≤ 9*(t : ℤ)^3 := by exact_mod_cast h₂
    have hC : (e : ℤ)*t^3 ≤ 3*(t : ℤ)^3 := by gcongr; exact_mod_cast he3
    have hM : 15*(a : ℤ)^2+9*a*(e*t^3)+3*(e*t^3)^2 ≤ 1485*(t : ℤ)^6 := by
      calc
        _ ≤ 15*(9*(t:ℤ)^3)^2+9*(9*(t:ℤ)^3)*(3*(t:ℤ)^3)+3*(3*(t:ℤ)^3)^2 := by gcongr
        _ = _ := by ring
    have gap := sextic_slope_gap (by exact_mod_cast ha) (by exact_mod_cast he)
      (by exact_mod_cast hv) (Int.natCast_nonneg s) (by exact_mod_cast ht) hdiv hg
    calc
      _ ≤ _ := gap
      _ ≤ (1+(s:ℤ)+s^2)*(1485*(t:ℤ)^6)*(|g|+1)^4 := by gcongr
      _ = _ := by ring
  · have hfar : 2*(t:ℤ)*u < (s:ℤ)*v := by exact_mod_cast (lt_of_not_ge hnear)
    rw [mul_assoc, hg] at hfar
    have hvS : (v : ℤ) ≤ s*v := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hsZ (Int.natCast_nonneg v))
    have hvH : (v : ℤ) ≤ 2*(|g|+1) := by linarith [neg_abs_le g]
    have hT : (1 : ℤ) ≤ (t:ℤ)^6 := one_le_pow₀ (by exact_mod_cast ht)
    calc
      _ ≤ 2*(|g|+1) := hvH
      _ = 2*1*1*(|g|+1)^1 := by ring
      _ ≤ 1485*(1+(s : ℤ)+s^2)*t^6*(|g|+1)^1 := by gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide : 1 ≤ 4)) (by positivity)

set_option maxRecDepth 16000 in
/-- The linear cube base is never equal or adjacent to a positive
multiple of the quadratic cube base, with no size limit on either. -/
theorem cube_bases_avoid_adjacent_multiples {a e u v s : ℕ}
    (ha : 0 < a) (he : e = 1 ∨ e = 3) (hu : 0 < u) (hv : 1 < v) (hs : 0 < s)
    (hsize : a^2*u^3 < e^2*v^3)
    (hdiv : ((e : ℤ)*v)^3 ∣ linearSextic a e u 1) :
    1 < |(u : ℤ)-s*v| := by
  let g : ℤ := u-(s:ℤ)*v
  change 1 < |g|
  by_contra! hgap
  obtain ⟨hminus, hplus⟩ := abs_le.mp hgap
  have hlin : (u : ℤ) = g+(s:ℤ)*v := by dsimp [g]; ring
  have hsv : (v : ℤ) ≤ (s:ℤ)*v := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ s by exact_mod_cast hs) (Int.natCast_nonneg v)
  have hvu : v ≤ 2*u := by
    have h : (v:ℤ) ≤ 2*(u:ℤ) := by
      linarith only [hlin, hsv, hminus, show (1:ℤ) ≤ u by exact_mod_cast hu]
    exact_mod_cast h
  have hc := slope_cofactor_bound (s := 1) (t := 1) (by decide) hsize (by simpa using hvu)
  have he₃ : e^2 ≤ 9 := by rcases he with h | h <;> norm_num [h]
  have ha₈ : a ≤ 8 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 9 ≤ a by omega) 2
    norm_num at hc this
    omega
  have hus : u < 3*v := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 3
    have h₂ := Nat.le_mul_of_pos_left (u^3) (pow_pos ha 2)
    have h₃ := Nat.mul_le_mul_right (v^3) he₃
    nlinarith only [h₁, h₂, h₃, hsize, pow_pos (show 0 < v by omega) 3]
  have hs₃ : s ≤ 3 := by
    by_contra! h
    have h₁ : (4:ℤ)*v ≤ (s:ℤ)*v := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 4 ≤ s by omega)) (Int.natCast_nonneg v)
    have h₂ : (u:ℤ) < 3*(v:ℤ) := by exact_mod_cast hus
    have h₃ : (1:ℤ) < v := by exact_mod_cast hv
    linarith only [hlin, hminus, h₁, h₂, h₃]
  have hraw : (v:ℤ)^3 ∣ linearSextic a e u 1 :=
    (dvd_mul_left ((v:ℤ)^3) ((e:ℤ)^3)).trans (by simpa only [mul_pow] using hdiv)
  have hfirst := (sextic_slope_divisors (t:=1) hraw (by simpa using hlin)).1
  have haM : (a:ℤ) ∈ Finset.Icc (1:ℤ) 8 := Finset.mem_Icc.mpr
    ⟨by exact_mod_cast ha, by exact_mod_cast ha₈⟩
  have heM : (e:ℤ) ∈ ({1,3} : Finset ℤ) := by rcases he with h|h <;> simp [h]
  have hgM : g ∈ ({-1,0,1} : Finset ℤ) := by simp; omega
  have bound : ∀ A ∈ Finset.Icc (1:ℤ) 8, ∀ E ∈ ({1,3} : Finset ℤ),
      ∀ G ∈ ({-1,0,1} : Finset ℤ), linearSextic A E G 1 ≤ 163 := by decide
  have hv₁₆₃ := (Int.le_of_dvd (linearSextic_pos (a:ℤ) g
    (show 0 < (e:ℤ) by rcases he with h|h <;> norm_num [h]) (by decide)) hfirst).trans
    (bound _ haM _ heM _ hgM)
  have check : ∀ A ∈ Finset.Icc (1:ℤ) 8, ∀ E ∈ ({1,3} : Finset ℤ),
      ∀ G ∈ ({-1,0,1} : Finset ℤ), ∀ V ∈ Finset.Icc (2:ℤ) 163,
      V ∣ linearSextic A E G 1 → ∀ S ∈ Finset.Icc (1:ℤ) 3,
      ¬ (E*V)^3 ∣ linearSextic A E (G+S*V) 1 := by decide
  rw [hlin] at hdiv
  exact check _ haM _ heM _ hgM _ (Finset.mem_Icc.mpr ⟨by exact_mod_cast hv, hv₁₆₃⟩)
    hfirst _ (Finset.mem_Icc.mpr ⟨by exact_mod_cast hs, by exact_mod_cast hs₃⟩) hdiv

/-- The linear cube also controls the quadratic cofactor in the reverse
direction, including when three divides the linear factor. -/
theorem reciprocal_cofactor_congruence {x u v m : ℕ}
    (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1)) (hq : x^2-x+1 = m*v^3) :
    (u:ℤ)^3 ∣ (m:ℤ)*v^3-3 := by
  let e := Nat.gcd 3 (x+1)
  have h₁ : (e:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast Nat.gcd_dvd_right 3 (x+1)
  have h₃ : (e:ℤ) ∣ 3 := by exact_mod_cast Nat.gcd_dvd_left 3 (x+1)
  obtain ⟨w, hw⟩ : (e:ℤ) ∣ (x:ℤ)-2 := by
    rw [show (x:ℤ)-2 = (x+1)-3 by ring]
    exact dvd_sub h₁ h₃
  obtain ⟨z, hz⟩ := hu
  have hz' : ((x:ℤ)+1)*e = (u:ℤ)^3*z := by exact_mod_cast hz
  have hq' := congrArg (fun n : ℕ => (n:ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq'
  refine ⟨(z:ℤ)*w, ?_⟩
  calc
    _ = ((x:ℤ)+1)*(x-2) := by rw [← hq']; ring
    _ = (((x:ℤ)+1)*e)*w := by rw [hw]; ring
    _ = _ := by rw [hz']; ring

private theorem quadratic_not_three_times_cube {x v : ℕ} (hv : 1 < v)
    (hq : x^2-x+1 = 3*v^3) : False := by
  by_cases hx : 2 < x
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n+3 := ⟨x-3, by omega⟩
    apply fermatLastTheoremThree (n+1) (3*v) (n+4) (by omega) (by positivity) (by omega)
    have hsub := Nat.sub_add_cancel (Nat.le_self_pow (by decide : 2 ≠ 0) (n+3))
    nlinarith only [hq, hsub]
  · have hlarge := Nat.pow_le_pow_left (show 2 ≤ v by omega) 3
    interval_cases x <;> norm_num at hq hlarge <;> omega

/-- The cofactor lies strictly between zero and the modulus. The cubic
residue +1 would force it to be 3, ruled out by Fermat's theorem for
exponent three. The residue -1 forces the precise cofactor `u³-3`. -/
theorem reciprocal_unit_classes {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hv : 1 < v) (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3) :
    (¬ (u:ℤ)^3 ∣ (v:ℤ)^3-1) ∧ ((u:ℤ)^3 ∣ (v:ℤ)^3+1 → m+3 = u^3) := by
  have hu₂ : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> norm_num at hsmall
    omega
  have hU : (3:ℤ) < (u:ℤ)^3 := by
    have h₈ : 8 ≤ u^3 := Nat.pow_le_pow_left hu₂ 3
    exact_mod_cast (show 3 < u^3 by omega)
  have hM : (0:ℤ) < m := by exact_mod_cast hm
  have hMU : (m:ℤ) < (u:ℤ)^3 := by exact_mod_cast hsmall
  have hQ := reciprocal_cofactor_congruence hu hq
  constructor
  · intro hr
    have hd : (u:ℤ)^3 ∣ (m:ℤ)-3 := by
      rw [show (m:ℤ)-3 = (m*v^3-3)-m*((v:ℤ)^3-1) by ring]
      exact dvd_sub hQ (dvd_mul_of_dvd_right hr (m:ℤ))
    have hzero := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    have hthree : m = 3 := by omega
    exact quadratic_not_three_times_cube hv (hthree ▸ hq)
  · intro hr
    have hd : (u:ℤ)^3 ∣ (m:ℤ)+3 := by
      rw [show (m:ℤ)+3 = m*((v:ℤ)^3+1)-(m*v^3-3) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hr (m:ℤ)) hQ
    have hzero := Int.eq_zero_of_abs_lt_dvd (dvd_sub hd (dvd_refl ((u:ℤ)^3))) (by
      rw [abs_lt]; omega)
    exact_mod_cast (show (m:ℤ)+3 = (u:ℤ)^3 by omega)

/-- Put `U=u³`, `V=v³`, and choose any representative `r` of `V mod U`.
With `q=(m*r-3)/U`, the cofactor `m` divides an integer depending only
on `a,e,q`. It is positive for `a > 0`, since four times its value is
`(2*q*e+3*a)²+3*a²`. The quotient is given as well. -/
theorem reciprocal_divisor_identity {a e U V x m r q j : ℤ} (hU : U ≠ 0)
    (ha : e*(x+1) = a*U) (hQ : x^2-x+1 = m*V) (hV : V = j*U+r)
    (hr : m*r = q*U+3) :
    m*(r*a^2-e^2*q*j) = 3*a^2+3*q*a*e+q^2*e^2 := by
  apply mul_left_cancel₀ (a := U^2) (pow_ne_zero _ hU)
  apply sub_eq_zero.mp
  calc
    _ = m*(r*(a*U)^2-e^2*(q*U)*(j*U)) -
        (3*(a*U)^2+3*(q*U)*(a*U)*e+(q*U)^2*e^2) := by ring
    _ = 0 := by
      rw [← ha, show q*U = m*r-3 by linarith only [hr],
        show j*U = V-r by linarith only [hV]]
      linear_combination e^2*(m*r-3)*hQ

private theorem quadratic_cube_base_mod_three {x v : ℕ} (hd : v^3 ∣ x^2-x+1) : v%3 = 1 := by
  have hvQ := (dvd_pow_self v (by decide : 3 ≠ 0)).trans hd
  have h₃ : ¬ 3 ∣ v := fun h => nine_not_dvd_quadratic x
    (((by decide : 9 ∣ 3^3).trans (pow_dvd_pow_of_dvd h 3)).trans hd)
  have factor : ∀ w : ℕ, w ∣ v → w%3 = 1 := by
    intro w
    induction w using induction_on_primes with
    | zero =>
      intro h
      have hv : v = 0 := by simpa using h
      exact (h₃ (hv ▸ dvd_zero 3)).elim
    | one => intro _; decide
    | prime_mul p w hp ih =>
      intro h
      have hpv := (dvd_mul_right p w).trans h
      rw [Nat.mul_mod, quadratic_prime_mod_three hp (fun hp₃ => h₃ (hp₃ ▸ hpv))
        (hpv.trans hvQ), ih ((dvd_mul_left w p).trans h)]
  exact factor _ dvd_rfl

/-- In the reciprocal residue -1 branch the linear factor is unramified.
The extra divisibility forces the quadratic cube base to grow at least
quadratically in the linear cube base. -/
theorem opposite_residue_growth {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hv : 1 < v) (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3)
    (hn : u^3 ∣ v^3+1) : Nat.gcd 3 (x+1) = 1 ∧ u^6 < 3*v^3 := by
  have hsum := (reciprocal_unit_classes hu hv hm hsmall hq).2 (by exact_mod_cast hn)
  have hvQ : v^3 ∣ x^2-x+1 := ⟨m, by simpa only [mul_comm] using hq⟩
  have hvmod := quadratic_cube_base_mod_three hvQ
  have hnot : ¬ 3 ∣ v^3+1 := by
    intro h
    have hzero := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.pow_mod v, hvmod] at hzero
    contradiction
  have hQ₃ : ¬ 3 ∣ x^2-x+1 := by
    rw [hq]
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h₁ | h₁
    · exact hnot ((hsum ▸ dvd_add h₁ (dvd_refl 3)).trans hn)
    · have := Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow h₁)
      omega
  have he : Nat.gcd 3 (x+1) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (x+1)) with h | h
    · exact h
    · obtain ⟨r, hr, _, _⟩ := quadratic_coprime_parts x
      exact (hQ₃ ⟨r, h ▸ hr⟩).elim
  refine ⟨he, ?_⟩
  rw [he, mul_one] at hu
  obtain ⟨a, ha⟩ := hu
  obtain ⟨j, hj⟩ := hn
  have ha₁ : (1:ℤ) ≤ a := by
    have : a ≠ 0 := by rintro rfl; simp at ha
    omega
  have hX : (x:ℤ)+1 = (u:ℤ)^3*a := by exact_mod_cast ha
  have hV : (v:ℤ)^3+1 = (u:ℤ)^3*j := by exact_mod_cast hj
  have hM : (m:ℤ)+3 = (u:ℤ)^3 := by exact_mod_cast hsum
  have hU : (3:ℤ) < (u:ℤ)^3 := by linarith [show (0:ℤ) < m by exact_mod_cast hm]
  have hq' := congrArg (fun w : ℕ => (w:ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq'
  have heq : ((j:ℤ)-a^2)*((u:ℤ)^3-3) = 3*(a:ℤ)^2-3*a+1 := by
    have h := reciprocal_divisor_identity (a:=(a:ℤ)) (e:=1) (U:=(u:ℤ)^3) (x:=(x:ℤ))
      (q:= -1) (r:= -1) (j:=(j:ℤ)) (by linarith only [hU])
      (by linarith only [hX]) hq' (by linarith only [hV]) (by linarith only [hM])
    rw [show (m:ℤ) = (u:ℤ)^3-3 by linarith only [hM]] at h
    linear_combination h
  have hpos : 0 < (j:ℤ)-a^2 := by
    by_contra! h
    nlinarith only [heq, mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (u:ℤ)^3-3 by omega),
      sq_nonneg (2*(a:ℤ)-1)]
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ (j:ℤ)-a^2 by omega)
    (show 0 ≤ (u:ℤ)^3-3 by omega)
  have h₂ : (u:ℤ)^3+2 ≤ 3*j := by
    nlinarith only [heq, h₁, ha₁, show 1 ≤ (j:ℤ)-a^2 by omega]
  exact_mod_cast (show (u:ℤ)^6 < 3*(v:ℤ)^3 by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (u:ℤ)^3 by omega), hU, hV])

private abbrev Eisen := QuadraticAlgebra ℤ (-1) (-1)

private def rootValue (x : ℤ) (z : Eisen) : ℤ := z.re-x*z.im

private theorem norm_coords (z : Eisen) : z.norm = z.re^2-z.re*z.im+z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private theorem rootValue_mul {x n l : ℤ} {z w : Eisen} (hn : n ∣ rootValue x z)
    (hl : l ∣ rootValue x w) (hQ : n*l ∣ x^2-x+1) : n*l ∣ rootValue x (z*w) := by
  rw [show rootValue x (z*w) = rootValue x z*rootValue x w-z.im*w.im*(x^2-x+1) by
    simp only [rootValue, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring]
  exact dvd_sub (mul_dvd_mul hn hl) (dvd_mul_of_dvd_right hQ _)

private theorem conjugate_factor_at_root {x : ℤ} {p : ℕ} (hp : p.Prime) {z : Eisen}
    (hz : z.norm = (p:ℤ)) (hQ : (p:ℤ) ∣ x^2-x+1) :
    (p:ℤ) ∣ rootValue x z ∨ (p:ℤ) ∣ rootValue x (star z) := by
  apply (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
  rw [show rootValue x z * rootValue x (star z) = z.norm-z.im^2*(x^2-x+1) by
    simp only [rootValue, norm_coords, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring, hz]
  exact dvd_sub dvd_rfl (dvd_mul_of_dvd_right hQ _)

private theorem oriented_norm {x : ℤ} {n : ℕ} (hn : n ≠ 0) (hQ : (n:ℤ) ∣ x^2-x+1)
    (k : ℤ) (hprime : ∀ p : ℕ, p.Prime → p ∣ n → ∃ z : Eisen, z.norm = (p:ℤ) ∧ k ∣ z.im) :
    ∃ z : Eisen, z.norm = (n:ℤ) ∧ (n:ℤ) ∣ rootValue x z ∧ k ∣ z.im := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => exact ⟨1, by simp, one_dvd _, by change k ∣ 0; exact dvd_zero _⟩
  | prime_mul p n hp ih =>
    have hn' : n ≠ 0 := right_ne_zero_of_mul hn
    have hpQ : (p:ℤ) ∣ x^2-x+1 := (show (p:ℤ) ∣ ((p*n:ℕ):ℤ) by exact_mod_cast (dvd_mul_right p n)).trans hQ
    have hnQ : (n:ℤ) ∣ x^2-x+1 := (show (n:ℤ) ∣ ((p*n:ℕ):ℤ) by exact_mod_cast (dvd_mul_left n p)).trans hQ
    obtain ⟨w, hw, hwr, hwi⟩ := ih hn' hnQ (fun q hq hqn => hprime q hq (hqn.trans (dvd_mul_left n p)))
    obtain ⟨z₀, hn₀, hi₀⟩ := hprime p hp (dvd_mul_right p n)
    obtain ⟨z, hz, hzr, hzi⟩ : ∃ z : Eisen, z.norm = (p:ℤ) ∧
        (p:ℤ) ∣ rootValue x z ∧ k ∣ z.im := by
      rcases conjugate_factor_at_root hp hn₀ hpQ with h|h
      · exact ⟨z₀, hn₀, h, hi₀⟩
      · exact ⟨star z₀, by simpa using hn₀, h, by simpa [QuadraticAlgebra.im_star] using hi₀⟩
    refine ⟨z*w, by rw [map_mul, hz, hw, Nat.cast_mul], ?_, ?_⟩
    · rw [Nat.cast_mul] at hQ ⊢
      exact rootValue_mul hzr hwr hQ
    · rw [QuadraticAlgebra.im_mul]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hwi _) (dvd_mul_of_dvd_left hzi _))
        (dvd_mul_of_dvd_right hwi _)

private theorem cube_im_mod_nine {z : Eisen} (h₃ : ¬ (3:ℤ) ∣ z.norm) : (9:ℤ) ∣ (z^3).im := by
  have hnorm : (z.re:ZMod 3)^2-(z.re:ZMod 3)*z.im+(z.im:ZMod 3)^2 ≠ 0 := by
    intro h
    apply h₃
    rw [norm_coords]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast; exact h
  have test : ∀ A B : ZMod 3, A^2-A*B+B^2 ≠ 0 → A*B*(A-B) = 0 := by decide
  have hmul : (3:ℤ) ∣ z.re*z.im*(z.re-z.im) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast; exact test _ _ hnorm
  obtain ⟨w, hw⟩ := hmul
  refine ⟨w, ?_⟩
  simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  linear_combination 3*hw

private theorem quotient_at_root {x l : ℤ} {z : Eisen} (hn : z.norm ≠ 0)
    (hQ : x^2-x+1 = z.norm*l) (hroot : z.norm ∣ rootValue x z) :
    ∃ w : Eisen, w.norm = l ∧ (⟨x,1⟩ : Eisen) = z*w := by
  obtain ⟨d,hd⟩ := hroot
  let c := x*d+l*z.im
  have h₁ : z.re-x*z.im = z.norm*d := hd
  have h₂ : x*(z.re-z.im)+z.im = z.norm*c := by
    dsimp [c]; linear_combination x*h₁+z.im*hQ
  have hr : x = z.re*c-z.im*d := by
    apply mul_left_cancel₀ (a:=z.norm) hn
    linear_combination z.re*h₂-z.im*h₁+x*(norm_coords z)
  have hi : 1 = z.re*d+z.im*c-z.im*d := by
    apply mul_left_cancel₀ (a:=z.norm) hn
    linear_combination (z.re-z.im)*h₁+z.im*h₂+(norm_coords z)
  have he : (⟨x,1⟩ : Eisen) = z*⟨c,d⟩ := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
      first | linear_combination hr | linear_combination hi
  refine ⟨⟨c,d⟩, ?_, he⟩
  apply mul_left_cancel₀ (a:=z.norm) hn
  rw [← map_mul, ← he, norm_coords, ← hQ]
  simp

private theorem oriented_cube_at_root {x : ℤ} {v : ℕ} (hv : v ≠ 0)
    (hvQ : (v:ℤ)^3 ∣ x^2-x+1) (hvrep : ∀ p : ℕ, p.Prime → p ∣ v → ∃ z : Eisen, z.norm = (p:ℤ)) :
    ∃ w : Eisen, w.norm = (v:ℤ) ∧ (v:ℤ)^3 ∣ rootValue x (w^3) := by
  have hv₂ := (pow_dvd_pow (v:ℤ) (by decide : 2 ≤ 3)).trans hvQ
  obtain ⟨w, hw, hwr, _⟩ := oriented_norm hv ((dvd_pow_self (v:ℤ) (by decide : 3 ≠ 0)).trans hvQ) 1
    (fun p hp h => (hvrep p hp h).imp (fun w hw => ⟨hw, one_dvd _⟩))
  have hw₂ : (v:ℤ)^2 ∣ rootValue x (w^2) := by
    simpa only [pow_two] using rootValue_mul hwr hwr (by simpa only [pow_two] using hv₂)
  exact ⟨w,hw,by simpa only [pow_succ (n:=2)] using
    rootValue_mul hw₂ hwr (by simpa only [pow_succ (n:=2)] using hvQ)⟩

private theorem modulus_nine_of_norm {x : ℤ} {z : Eisen} (hQ : z.norm = x^2-x+1)
    (hroot : z.norm ∣ rootValue x z) (hi : (9:ℤ) ∣ z.im) : x%9 = 0 ∨ x%9 = 1 := by
  have hn : z.norm ≠ 0 := by nlinarith only [sq_nonneg (2*x-1), hQ]
  obtain ⟨⟨c,d⟩,hu,he⟩ := quotient_at_root (l:=1) hn (by simpa only [mul_one] using hQ.symm) hroot
  have hr : x = z.re*c-z.im*d := by
    simpa [QuadraticAlgebra.re_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.re he
  have him : 1 = z.re*d+z.im*c-z.im*d := by
    simpa [QuadraticAlgebra.im_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.im he
  have hcu : c^2-c*d+d^2 = 1 := by simpa only [norm_coords] using hu
  have hLo : -1 ≤ c ∧ c ≤ 1 ∧ -1 ≤ d ∧ d ≤ 1 := by
    have hc : 3*c^2 ≤ 4 := by nlinarith only [sq_nonneg (2*d-c), hcu]
    have hd' : 3*d^2 ≤ 4 := by nlinarith only [sq_nonneg (2*c-d), hcu]
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;> nlinarith
  obtain ⟨k, hk⟩ := hi
  have finish (A C D X K : ℤ) (hc₁ : -1 ≤ C) (hc₂ : C ≤ 1) (hd₁ : -1 ≤ D) (hd₂ : D ≤ 1)
      (hc : C^2-C*D+D^2 = 1) (hr : X = A*C-9*K*D) (hi : 1 = A*D+9*K*C-9*K*D) :
      X%9 = 0 ∨ X%9 = 1 := by
    interval_cases C <;> interval_cases D <;> norm_num at * <;> omega
  rw [hk] at hr him
  exact finish _ _ _ _ _ hLo.1 hLo.2.1 hLo.2.2.1 hLo.2.2.2 hcu hr him

private theorem norm_mod_nine_of_reps {x v m : ℕ} (hq : x^2-x+1 = m*v^3)
    (hvmod : v%3 = 1)
    (hmrep : ∀ p : ℕ, p.Prime → p ∣ m → ∃ z : Eisen, z.norm = (p:ℤ) ∧ (9:ℤ) ∣ z.im)
    (hvrep : ∀ p : ℕ, p.Prime → p ∣ v → ∃ z : Eisen, z.norm = (p:ℤ)) :
    x%9 = 0 ∨ x%9 = 1 := by
  have hm : m ≠ 0 := by rintro rfl; simp at hq
  have hv : v ≠ 0 := by omega
  have hq' := congrArg (fun n : ℕ => (n:ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq'
  have hmQ : (m:ℤ) ∣ (x:ℤ)^2-x+1 := ⟨(v:ℤ)^3, hq'⟩
  have hvQ : (v:ℤ)^3 ∣ (x:ℤ)^2-x+1 := ⟨(m:ℤ), by rw [hq',mul_comm]⟩
  obtain ⟨z, hz, hzr, hzi⟩ := oriented_norm hm hmQ 9 hmrep
  obtain ⟨w,hw,hw₃⟩ := oriented_cube_at_root hv hvQ hvrep
  have hwi := cube_im_mod_nine (z:=w) (by
    rw [hw]
    intro h
    have hn : 3 ∣ v := by exact_mod_cast h
    have := Nat.mod_eq_zero_of_dvd hn
    omega)
  have hziw : (9:ℤ) ∣ (z*w^3).im := by
    rw [QuadraticAlgebra.im_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hwi _) (dvd_mul_of_dvd_left hzi _))
      (dvd_mul_of_dvd_right hwi _)
  have nrm : (z*w^3).norm = (x:ℤ)^2-x+1 := by rw [map_mul,map_pow,hz,hw,hq']
  have div : (z*w^3).norm ∣ rootValue x (z*w^3) := by
    rw [map_mul,map_pow,hz,hw]
    exact rootValue_mul hzr hw₃ (by rw [hq'])
  exact_mod_cast modulus_nine_of_norm nrm div hziw

section CubicJacobi

open Finset
open scoped Classical

private theorem charKernel_product {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) :
    let H := Finset.univ.filter (fun t : F => χ t = 1)
    ∏ t ∈ H.erase 1, (1-t) = (H.card : F) := by
  classical
  let H := Finset.univ.filter (fun t : F => χ t = 1)
  change ∏ t ∈ H.erase 1, (1-t) = (H.card:F)
  have memH (t : F) : t ∈ H ↔ χ t = 1 := by simp [H]
  have ho : (1:F) ∈ H := (memH _).mpr (map_one χ)
  have hn := Finset.card_ne_zero.mpr (⟨_, ho⟩ : H.Nonempty)
  have hpow (t : F) (ht : t ∈ H) : t^H.card = 1 := by
    let K := χ.toUnitHom.ker
    have htn : t ≠ 0 := by rintro rfl; simp [H, MulChar.map_zero] at ht
    let eqv : K ≃ H := {
      toFun := fun w => ⟨(w.val:F), (memH _).mpr (congrArg Units.val w.prop)⟩
      invFun := fun w => ⟨Units.mk0 (w.val:F) (by
        intro hz; have h := (memH _).mp w.prop; simp [hz, MulChar.map_zero] at h), by
        apply Units.ext; exact (memH _).mp w.prop⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => rfl }
    let w : K := ⟨Units.mk0 t htn, by apply Units.ext; exact (memH _).mp ht⟩
    have h := congrArg (fun k : K => (k.val:F)) (pow_card_eq_one (x:=w))
    change t^(Fintype.card K) = 1 at h
    simpa only [Fintype.card_congr eqv, Fintype.card_coe] using h
  let f : Polynomial F := Polynomial.X^H.card-1
  have hf : f.Monic := by simpa [f] using Polynomial.monic_X_pow_sub_C (1:F) hn
  have hdeg : f.natDegree = H.card := by simpa [f] using Polynomial.natDegree_X_pow_sub_C (n:=H.card) (r:=(1:F))
  have hroots : f.roots = H.val := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    (fun t ht => by simp [f, hpow t ht]) hdeg.le hf.ne_zero
  have hsplit : f.Splits := Polynomial.splits_iff_card_roots.mpr (by rw [hroots,hdeg]; rfl)
  have hprod := hsplit.eq_prod_roots_of_monic hf
  rw [hroots] at hprod
  have der := Polynomial.eval_multiset_prod_X_sub_C_derivative (S:=H.val) (r:=1) ho
  rw [← hprod] at der
  rw [Finset.prod_eq_multiset_prod, Finset.erase_val]
  simpa [f, Polynomial.derivative_pow] using der.symm

private theorem cubicIndicator {F : Type*} [Field F] (χ : MulChar F ℂ) (hχ : χ^3 = 1) (t : F) :
    (1 : MulChar F ℂ) t + χ t + χ⁻¹ t = if χ t = 1 then 3 else 0 := by
  classical
  by_cases ht : t = 0
  · simp only [ht, MulChar.map_zero, zero_add, zero_ne_one, if_false]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ht), MulChar.inv_apply_eq_inv']
  have hpow : (χ t)^3 = 1 := by
    rw [← χ.pow_apply' (by decide : 3 ≠ 0), hχ, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
  by_cases h : χ t = 1
  · simp [h]; norm_num
  rw [if_neg h]
  have hq := (mul_eq_zero.mp (show (χ t-1)*((χ t)^2+χ t+1) = 0 by linear_combination hpow)).resolve_left
    (sub_ne_zero.mpr h)
  have hn : χ t ≠ 0 := fun hz => by simp [hz] at hpow
  field_simp
  linear_combination hq

private theorem cubicJacobiKernel {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hord : orderOf χ = 3) :
    let H := Finset.univ.filter (fun t : ZMod p => χ t = 1)
    3*H.card = p-1 ∧ jacobiSum χ χ = 2+3*∑ t ∈ H.erase 1, χ (1-t) := by
  classical
  let H := Finset.univ.filter (fun t : ZMod p => χ t = 1)
  change 3*H.card = p-1 ∧ jacobiSum χ χ = 2+3*∑ t ∈ H.erase 1, χ (1-t)
  have hpow : χ^3 = 1 := hord ▸ pow_orderOf_eq_one χ
  have hne : χ ≠ 1 := by intro h; simp [h] at hord
  have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have hneg : χ (-1) = 1 := MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hpow
  have ident := cubicIndicator χ hpow
  constructor
  · have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun t _ => ident t)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hne,
      MulChar.sum_eq_zero_of_ne_one hinv, MulChar.sum_one_eq_card_units,
      Fintype.card_units, ZMod.card] at h
    have hs : (∑ t : ZMod p, (if χ t = 1 then (3:ℂ) else 0)) = H.card*3 := by
      rw [← Finset.sum_filter]; simp [H]
    rw [hs] at h
    exact_mod_cast (show (3:ℂ)*(H.card:ℂ) = ((p-1:ℕ):ℂ) by linear_combination -h)
  · have h : jacobiSum 1 χ + jacobiSum χ χ + jacobiSum χ⁻¹ χ =
        3*∑ t ∈ H, χ (1-t) := by
      unfold jacobiSum
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        show H = Finset.univ.filter (fun t : ZMod p => χ t = 1) by rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      rw [← add_mul, ← add_mul, ident]
      split_ifs <;> simp
    have hz := jacobiSum_nontrivial_inv hne
    rw [jacobiSum_one_nontrivial hne, jacobiSum_comm χ⁻¹ χ, hz, hneg] at h
    have hcut := Finset.sum_erase_add (s:=H) (f:=fun t => χ (1-t))
      (a:=1) (show (1:ZMod p) ∈ H by simp [H])
    simp only [sub_self, MulChar.map_zero, add_zero] at hcut
    rw [hcut]
    linear_combination h


private theorem cubic_value_counts {ι : Type*} (S : Finset ι) (f : ι → ℂ) (ω : ℂ)
    (hf : ∀ i ∈ S, f i = 1 ∨ f i = ω ∨ f i = ω^2) :
    ∃ a b c : ℕ, (∑ i ∈ S, f i) = (a:ℂ)+b*ω+c*ω^2 ∧ (∏ i ∈ S, f i) = ω^(b+2*c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,c,hs,hp⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hs, hp]
    rcases hf i (Finset.mem_insert_self _ _) with h|h|h
    · exact ⟨a+1,b,c, by rw [h]; push_cast; ring, by rw [h, one_mul]⟩
    · refine ⟨a,b+1,c,by rw [h]; push_cast; ring, ?_⟩
      rw [h, show b+1+2*c = 1+(b+2*c) by omega, pow_add ω 1 (b+2*c), pow_one]
    · refine ⟨a,b,c+1,by rw [h]; push_cast; ring, ?_⟩
      rw [h, show b+2*(c+1) = 2+(b+2*c) by omega, pow_add ω 2 (b+2*c)]

/-- The cubic Jacobi sum represents a split prime by the Eisenstein norm.
When 3 is a cube modulo that prime, the second coordinate is a multiple of 9. -/
private theorem cubic_prime_norm {p : ℕ} (hp : p.Prime) (hpmod : p%3 = 1) :
    ∃ z : Eisen, z.norm = (p:ℤ) ∧ ((∃ t : ZMod p, t^3 = 3) → (9:ℤ) ∣ z.im) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  have hp2 := hp.two_le
  obtain ⟨χ, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod p)
    (show 3 ∣ Fintype.card (ZMod p)-1 by rw [ZMod.card]; omega) hω
  let H := Finset.univ.filter (fun t : ZMod p => χ t = 1)
  obtain ⟨hcard, hJ⟩ := cubicJacobiKernel hord
  change 3*H.card = p-1 at hcard
  change jacobiSum χ χ = 2+3*∑ t ∈ H.erase 1, χ (1-t) at hJ
  have hpow : χ^3 = 1 := hord ▸ pow_orderOf_eq_one χ
  have hvals (t : ZMod p) (ht : t ∈ H.erase 1) :
      χ (1-t) = 1 ∨ χ (1-t) = ω ∨ χ (1-t) = ω^2 := by
    obtain ⟨k,hk,h⟩ := MulChar.exists_apply_eq_pow hpow hω
      (sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase ht)))
    interval_cases k <;> simp_all
  obtain ⟨a,b,c,hs,hprod⟩ := cubic_value_counts (H.erase 1) (fun t => χ (1-t)) ω hvals
  let A : ℤ := 2+3*((a:ℤ)-c)
  let B : ℤ := 3*((b:ℤ)-c)
  have hquad : ω^2+ω+1 = 0 :=
    (mul_eq_zero.mp (show (ω-1)*(ω^2+ω+1) = 0 by linear_combination hω.pow_eq_one)).resolve_left
      (sub_ne_zero.mpr (hω.ne_one (by decide)))
  have hjcoord : jacobiSum χ χ = (A:ℂ)+B*ω := by
    rw [hJ,hs]
    dsimp [A,B]; push_cast
    linear_combination (3*(c:ℂ))*hquad
  have hstarω : star ω = ω^2 := calc
    star ω = ω⁻¹ := (Complex.inv_eq_conj (hω.norm'_eq_one (by decide))).symm
    _ = ω^2 := by
      have hn : ω ≠ 0 := by intro hz; simpa [hz] using hω.pow_eq_one
      apply mul_left_cancel₀ (a:=ω) hn
      rw [mul_inv_cancel₀ hn]
      linear_combination -hω.pow_eq_one
  have hstarJ : star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    simp only [jacobiSum, star_sum, star_mul', MulChar.star_apply']
  have hne : χ ≠ 1 := by intro h; simp [h] at hord
  have hne₂ : χ*χ ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (show χ^2 = 1 by simpa only [pow_two] using h)
    rw [hord] at hd
    contradiction
  have hN := jacobiSum_mul_jacobiSum_inv
    (show ringChar ℂ ≠ ringChar (ZMod p) by rw [ringChar.eq ℂ 0, ZMod.ringChar_zmod_n]; omega) hne hne hne₂
  rw [ZMod.card, ← hstarJ, hjcoord] at hN
  simp only [star_add, star_mul', star_intCast, hstarω] at hN
  have hn : (A:ℂ)^2-A*B+B^2 = (p:ℂ) := by
    linear_combination hN - ((A:ℂ)*B)*hquad - (B:ℂ)^2*hω.pow_eq_one
  refine ⟨⟨A,B⟩, ?_, ?_⟩
  · rw [norm_coords]
    change A^2-A*B+B^2 = (p:ℤ)
    exact_mod_cast hn
  · rintro ⟨t,ht⟩
    have h₃ : (3:ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
    have ht₀ : t ≠ 0 := by rintro rfl; simp at ht; exact h₃ ht.symm
    have hc₃ : χ 3 = 1 := by
      rw [← ht, map_pow, ← χ.pow_apply' (by decide : 3 ≠ 0), hpow,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr ht₀)]
    have hcZ : (3:ZMod p)*H.card = -1 := by
      have hh : 3*H.card+1 = p := by omega
      have hh' := congrArg (fun n : ℕ => (n:ZMod p)) hh
      push_cast at hh'
      rw [ZMod.natCast_self] at hh'
      linear_combination hh'
    have hneg : χ (-1) = 1 := MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hpow
    have hc₁ := congrArg χ hcZ
    rw [map_mul, hc₃, one_mul, hneg] at hc₁
    have hchar := congrArg χ (charKernel_product χ)
    rw [map_prod] at hchar
    change (∏ t ∈ H.erase 1, χ (1-t)) = χ H.card at hchar
    have hd := hω.dvd_of_pow_eq_one (b+2*c) (hprod.symm.trans (hchar.trans hc₁))
    obtain ⟨k,hk⟩ := hd
    change (9:ℤ) ∣ 3*((b:ℤ)-c)
    exact ⟨(k:ℤ)-c, by omega⟩

end CubicJacobi

private theorem cube_base_prime_norms {x v : ℕ} (hvQ : v^3 ∣ x^2-x+1) :
    ∀ p : ℕ, p.Prime → p ∣ v → ∃ z : Eisen, z.norm = (p:ℤ) := by
  intro p hp hpv
  have hp₃ : p ≠ 3 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hpv
    have := quadratic_cube_base_mod_three hvQ
    omega
  obtain ⟨z,hz,_⟩ := cubic_prime_norm hp (quadratic_prime_mod_three hp hp₃
    ((hpv.trans (dvd_pow_self v (by decide : 3 ≠ 0))).trans hvQ))
  exact ⟨z,hz⟩

private theorem eisenstein_cube_factorization {x v m : ℕ} (hq : x^2-x+1 = m*v^3) :
    ∃ z w : Eisen, z.norm = (m:ℤ) ∧ w.norm = (v:ℤ) ∧ (⟨(x:ℤ),1⟩ : Eisen) = w^3*z ∧ 0 ≤ z.im := by
  have hvQ : v^3 ∣ x^2-x+1 := ⟨m,by simpa only [mul_comm] using hq⟩
  have hv : v ≠ 0 := by rintro rfl; simp at hq
  have hq' := congrArg (fun n : ℕ => (n:ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq'
  have he : (x:ℤ)^2-x+1 = (v:ℤ)^3*m := by rw [hq',mul_comm]
  obtain ⟨w,hw,hd⟩ := oriented_cube_at_root hv ⟨(m:ℤ),he⟩ (cube_base_prime_norms hvQ)
  have hn : (w^3).norm = (v:ℤ)^3 := by rw [map_pow,hw]
  obtain ⟨z,hz,hmul⟩ := quotient_at_root (z:=w^3) (by rw [hn]; exact pow_ne_zero _ (by exact_mod_cast hv))
    (hn ▸ he) (hn ▸ hd)
  by_cases hi : 0 ≤ z.im
  · exact ⟨z,w,hz,hw,hmul,hi⟩
  · have negNorm (a : Eisen) : (-a).norm=a.norm := by simp [norm_coords]
    exact ⟨-z,-w,(negNorm z).trans hz,(negNorm w).trans hw, by rw [hmul]; ring,
      by change 0 ≤ -z.im; omega⟩

/-- Extracting the cube in the Eisenstein integers gives a binary cubic
Thue equation. Conversely its two coordinates recover the given x and v. -/
theorem quadratic_cofactor_iff_thue {x v m : ℕ} : x^2-x+1 = m*v^3 ↔
    ∃ A B s t : ℤ, 0 ≤ B ∧ A^2-A*B+B^2 = (m:ℤ) ∧ s^2-s*t+t^2 = (v:ℤ) ∧
      (x:ℤ) = A*(s^3+t^3-3*s*t^2)-B*(3*s*t*(s-t)) ∧
      B*s^3+3*(A-B)*s^2*t-3*A*s*t^2+B*t^3 = 1 := by
  constructor
  · intro hq
    obtain ⟨z,w,hz,hw,hprod,hB⟩ := eisenstein_cube_factorization hq
    refine ⟨z.re,z.im,w.re,w.im,hB,(norm_coords z).symm.trans hz,(norm_coords w).symm.trans hw,?_,?_⟩
    · have h := congrArg QuadraticAlgebra.re hprod
      simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at h
      linear_combination h
    · have h := congrArg QuadraticAlgebra.im hprod
      simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at h
      linear_combination -h
  · rintro ⟨A,B,s,t,_,hm,hv,hx,hi⟩
    let C := s^3+t^3-3*s*t^2
    let D := 3*s*t*(s-t)
    have hD : B*C+(A-B)*D = 1 := by dsimp [C,D]; linear_combination hi
    have hnorm : C^2-C*D+D^2 = (s^2-s*t+t^2)^3 := by dsimp [C,D]; ring
    have h : (x:ℤ)^2-x+1 = m*(v:ℤ)^3 := calc
      _ = (A*C-B*D)^2-(A*C-B*D)*(B*C+(A-B)*D)+(B*C+(A-B)*D)^2 := by
        change (x:ℤ) = A*C-B*D at hx
        rw [hD, ← hx]; ring
      _ = (A^2-A*B+B^2)*(C^2-C*D+D^2) := by ring
      _ = _ := by rw [hnorm,hm,hv]
    exact_mod_cast (show ((x^2-x+1:ℕ):ℤ) = ((m*v^3:ℕ):ℤ) by
      push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)]; exact h)

private theorem thue_coordinate_mod_eighteen {A B s t : ℤ}
    (hi : B*s^3+3*(A-B)*s^2*t-3*A*s*t^2+B*t^3 = 1) : B%18=1 ∨ B%18=17 := by
  let C (s t : ZMod 18) := s^3+t^3-3*s*t^2
  let D (s t : ZMod 18) := 3*s*t*(s-t)
  have h := congrArg (fun n : ℤ => (n:ZMod 18)) hi
  push_cast at h
  have hF : (B:ZMod 18)*C s t+(A-B)*D s t = 1 := by dsimp [C,D]; linear_combination h
  have table : ∀ s t : ZMod 18, (D s t=0 ∧ (C s t=1 ∨ C s t=-1)) ∨
      (9*C s t=0 ∧ 9*D s t=0) ∨ (6*C s t=0 ∧ 6*D s t=0) := by decide
  have ann {k : ZMod 18} (hC : k*C s t=0) (hD : k*D s t=0) : k=0 := calc
    _ = k*((B:ZMod 18)*C s t+(A-B)*D s t) := by rw [hF,mul_one]
    _ = B*(k*C s t)+(A-B)*(k*D s t) := by ring
    _ = _ := by rw [hC,hD]; ring
  have hB : (B:ZMod 18)=1 ∨ (B:ZMod 18)= -1 := by
    rcases table s t with ⟨hD,hC|hC⟩ | ⟨hC,hD⟩ | ⟨hC,hD⟩
    · left; simpa [hD,hC] using hF
    · right; simp [hD,hC] at hF; linear_combination -hF
    · exact ((by decide : (9:ZMod 18)≠0) (ann hC hD)).elim
    · exact ((by decide : (6:ZMod 18)≠0) (ann hC hD)).elim
  rcases hB with h|h
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B-1) 18).mp (by push_cast; rw [h]; ring)
    omega
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B-17) 18).mp (by push_cast; rw [h]; decide)
    omega

/-- The second coordinate of some norm representation of every quadratic
cofactor is ±1 modulo 18, and its square is a cube modulo the cofactor. -/
theorem cofactor_norm_cube_test {x v m : ℕ} (hq : x^2-x+1 = m*v^3) :
    ∃ A B L : ℤ, A^2-A*B+B^2 = (m:ℤ) ∧ (B%18=1 ∨ B%18=17) ∧ (m:ℤ) ∣ L^3-B^2 := by
  obtain ⟨A,B,s,t,_,hm,_,_,hi⟩ := quadratic_cofactor_iff_thue.mp hq
  refine ⟨A,B,B*s+(A-B)*t,hm,thue_coordinate_mod_eighteen hi,3*B*s*t^2+(A-2*B)*t^3,?_⟩
  rw [← hm]
  linear_combination B^2*hi

/-- In the same representation the second coordinate is itself a unit cube
modulo m, and its quotient into the first coordinate gives x modulo m. -/
theorem cofactor_oriented_cube_test {x v m : ℕ} (hq : x^2-x+1 = m*v^3) :
    ∃ A B : ℤ, A^2-A*B+B^2 = (m:ℤ) ∧ (B%18=1 ∨ B%18=17) ∧
      IsUnit (B:ZMod m) ∧ (A:ZMod m) = x*B ∧ ∃ r : ZMod m, r^3 = B := by
  obtain ⟨A,B,s,t,_,hm,_,hx,hi⟩ := quadratic_cofactor_iff_thue.mp hq
  let C := s^3+t^3-3*s*t^2
  let D := 3*s*t*(s-t)
  let L := B*s+(A-B)*t
  change (x:ℤ) = A*C-B*D at hx
  have hONE : B*C+(A-B)*D = 1 := by dsimp [C,D]; linear_combination hi
  have hA : A-(x:ℤ)*B = m*D := by
    rw [← hm]; linear_combination -A*hONE-B*hx
  have hL : (m:ℤ) ∣ L^3-B^2 := by
    refine ⟨3*B*s*t^2+(A-2*B)*t^3,?_⟩
    dsimp [L]; rw [← hm]; linear_combination B^2*hi
  have h1 := congrArg (fun n : ℤ => (n:ZMod m)) hONE
  have ha := congrArg (fun n : ℤ => (n:ZMod m)) hA
  have hl := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hL
  push_cast at h1 ha hl
  rw [ZMod.natCast_self,zero_mul,sub_eq_zero] at ha
  rw [sub_eq_zero] at hl
  rw [ha] at h1
  let I : ZMod m := C+((x:ZMod m)-1)*D
  have hinv : (B:ZMod m)*I=1 := by dsimp [I]; linear_combination h1
  refine ⟨A,B,hm,thue_coordinate_mod_eighteen hi, ⟨Units.mkOfMulEqOne _ _ hinv,rfl⟩,ha,
    (L:ZMod m)^2*I,?_⟩
  calc
    _ = ((L:ZMod m)^3)^2*I^3 := by ring
    _ = (B:ZMod m)*(B*I)^3 := by rw [hl]; ring
    _ = _ := by rw [hinv]; ring

private theorem norm_second_coordinate_bound {A B : ℤ} {m : ℕ}
    (hN : A^2-A*B+B^2 = (m:ℤ)) (hB : B%18=1 ∨ B%18=17) :
    3*B.natAbs^2 ≤ 4*m ∧ (B.natAbs%18=1 ∨ B.natAbs%18=17) ∧
      (4*m-3*B.natAbs^2).sqrt^2 = 4*m-3*B.natAbs^2 := by
  have h : (2*A-B).natAbs^2+3*B.natAbs^2 = 4*m := by
    exact_mod_cast (show ((2*A-B).natAbs:ℤ)^2+3*(B.natAbs:ℤ)^2=4*(m:ℤ) by
      simp only [Int.natCast_natAbs, sq_abs]; linear_combination 4*hN)
  refine ⟨by omega,?_,?_⟩
  · rcases le_or_gt 0 B with hb|hb
    · have : (B.natAbs:ℤ)=B := by rw [Int.natCast_natAbs,abs_of_nonneg hb]
      omega
    · have : (B.natAbs:ℤ)= -B := by rw [Int.natCast_natAbs,abs_of_neg hb]
      omega
  · rw [show 4*m-3*B.natAbs^2 = (2*A-B).natAbs^2 by omega,Nat.sqrt_eq']

set_option maxRecDepth 8000 in
/-- The cofactor 102691 passes the prime splitting and mod-nine tests.
Its possible second coordinates nevertheless fail the cube test modulo 103. -/
theorem no_quadratic_cofactor_102691 (x v : ℕ) : x^2-x+1 ≠ 102691*v^3 := by
  intro hq
  obtain ⟨A,B,L,hN,hB,hL⟩ := cofactor_norm_cube_test hq
  obtain ⟨hb,hmod,hsq⟩ := norm_second_coordinate_bound hN hB
  have hb' : B.natAbs < 371 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have candidates (b : ℕ) (hb : b<371) (hmod : b%18=1 ∨ b%18=17)
      (h : (410764-3*b^2).sqrt^2 = 410764-3*b^2) : b=71 ∨ b=181 := by
    let j := b/18
    have hj : j ≤ 20 := by dsimp [j]; omega
    rcases (show b=18*j+1 ∨ b=18*j+17 by dsimp [j]; omega) with he|he <;>
      rw [he] at h ⊢ <;> interval_cases j <;> norm_num at h <;> (first | (solve | norm_num) | omega)
  have hc := candidates B.natAbs hb' hmod hsq
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 103).mpr
    ((by decide : (103:ℤ) ∣ (102691:ℕ)).trans hL)
  push_cast at hz
  have hs : (B:ZMod 103)^2 = (B.natAbs:ZMod 103)^2 := by
    have h := congrArg (fun n : ℤ => (n:ZMod 103))
      (show B^2 = (B.natAbs:ℤ)^2 by simp)
    simp only [Int.cast_pow, Int.cast_natCast] at h
    exact h
  have bad : ∀ r : ZMod 103, r^3 ≠ (71:ZMod 103)^2 ∧ r^3 ≠ (181:ZMod 103)^2 := by decide
  have hcube := sub_eq_zero.mp hz
  rw [hs] at hcube
  rcases hc with hc|hc
  · rw [hc] at hcube; exact (bad L).1 hcube
  · rw [hc] at hcube; exact (bad L).2 hcube

def thue51913 {R : Type*} [CommRing R] (s t : R) : R :=
  253*s^3-567*s^2*t-192*s*t^2+253*t^3

/-- The two projective points have coprime denominators. -/
theorem thue51913_projective_points :
    thue51913 (89 : ℤ) 36 = 185^3 ∧
    thue51913 (56936311 : ℤ) 18417826 = 220468253^3 ∧
    Nat.Coprime 185 220468253 := by
  decide

private theorem thue51913_mod_of_point {n d : ℕ} {a b : ℤ}
    (h : thue51913 a b = (d : ℤ)^3) (hd : d.Coprime n) :
    ∃ s t : ZMod n, thue51913 s t = 1 := by
  let u := ZMod.unitOfCoprime d hd
  let c : ZMod n := ↑u⁻¹
  have hc : (d : ZMod n)*c = 1 := by
    change (↑u : ZMod n) * ↑u⁻¹ = 1
    simp
  have hcast := congrArg (fun z : ℤ => (z : ZMod n)) h
  simp only [thue51913, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast] at hcast
  refine ⟨(a : ZMod n)*c, (b : ZMod n)*c, ?_⟩
  calc
    _ = thue51913 (a : ZMod n) (b : ZMod n) * c^3 := by unfold thue51913; ring
    _ = ((d : ZMod n)*c)^3 := by rw [mul_pow]; unfold thue51913; rw [hcast]
    _ = 1 := by rw [hc,one_pow]

/-- All positive moduli admit a solution to the same binary cubic. -/
theorem thue51913_mod_everywhere (n : ℕ) (hn : n ≠ 0) :
    ∃ s t : ZMod n, thue51913 s t = 1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    obtain ⟨h₁,h₂,hcop⟩ := thue51913_projective_points
    by_cases hd : p ∣ 185
    · have hc := hcop.coprime_dvd_left hd
      exact thue51913_mod_of_point h₂ (hc.symm.pow_right k)
    · exact thue51913_mod_of_point h₁ ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right k)
  | coprime a b ha hb hab ia ib =>
    obtain ⟨sa,ta,h₁⟩ := ia (by omega)
    obtain ⟨sb,tb,h₂⟩ := ib (by omega)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (sa,sb),e.symm (ta,tb),e.injective ?_⟩
    simp only [thue51913,map_add,map_sub,map_mul,map_pow,map_ofNat,e.apply_symm_apply,map_one]
    exact Prod.ext h₁ h₂

private theorem norm_coordinates_51913 {A B : ℤ} (hpos : 0 ≤ B)
    (hN : A^2-A*B+B^2 = 51913) (hmod₁₈ : B%18=1 ∨ B%18=17) :
    B = 253 ∧ (A = 64 ∨ A = 189) := by
  obtain ⟨hb,hmod,hsq⟩ := norm_second_coordinate_bound (m:=51913) hN hmod₁₈
  have hb' : B.natAbs < 264 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have onlyB (b : ℕ) (hb : b<264) (hmod : b%18=1 ∨ b%18=17)
      (h : (207652-3*b^2).sqrt^2 = 207652-3*b^2) : b=253 := by
    let j := b/18
    have hj : j ≤ 14 := by dsimp [j]; omega
    rcases (show b=18*j+1 ∨ b=18*j+17 by dsimp [j]; omega) with he|he <;>
      rw [he] at h ⊢ <;> interval_cases j <;> norm_num at h <;> (first | (solve | norm_num) | omega)
  have hb253 := onlyB _ hb' hmod hsq
  have : (B.natAbs:ℤ) = B := by rw [Int.natCast_natAbs, abs_of_nonneg hpos]
  obtain rfl : B=253 := by omega
  have hA : (A-64)*(A-189)=0 := by linear_combination hN
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp hA with h|h <;> omega

/-- Exchanging the two variables identifies the two conjugate cubics.
Thus any integral point with cofactor 51913 must give value one for this
single form, even without a congruence condition on x. -/
theorem thue51913_of_quadratic_cofactor {x v : ℕ} (hq : x^2-x+1 = 51913*v^3) :
    ∃ s t : ℤ, thue51913 s t = 1 := by
  obtain ⟨A,B,s,t,hpos,hN,_,_,hi⟩ := quadratic_cofactor_iff_thue.mp hq
  obtain ⟨rfl,hA⟩ := norm_coordinates_51913 hpos hN (thue_coordinate_mod_eighteen hi)
  rcases hA with rfl|rfl
  · exact ⟨s,t,by unfold thue51913; linear_combination hi⟩
  · exact ⟨t,s,by unfold thue51913; linear_combination hi⟩

/-- At u=47 the reciprocal residue 2 gives m=51913. As soon as 47 divides
x+1, only one of the oriented norm representations gives a viable cubic. -/
theorem quadratic_cofactor_51913_iff {x v : ℕ} (hu : 47 ∣ x+1) :
    x^2-x+1 = 51913*v^3 ↔ ∃ s t : ℤ, s^2-s*t+t^2 = (v:ℤ) ∧
      (x:ℤ) = 64*(s^3+t^3-3*s*t^2)-253*(3*s*t*(s-t)) ∧
      253*s^3-567*s^2*t-192*s*t^2+253*t^3 = 1 := by
  constructor
  · intro hq
    obtain ⟨A,B,s,t,hpos,hN,hv,hx,hi⟩ := quadratic_cofactor_iff_thue.mp hq
    obtain ⟨rfl,hA⟩ := norm_coordinates_51913 hpos hN (thue_coordinate_mod_eighteen hi)
    rcases hA with rfl|rfl
    · exact ⟨s,t,hv,hx,by linear_combination hi⟩
    · let : Fact (Nat.Prime 47) := ⟨by decide⟩
      have hzero := (ZMod.natCast_eq_zero_iff _ 47).mpr hu
      have hX := congrArg (fun n : ℤ => (n:ZMod 47)) hx
      have hI := congrArg (fun n : ℤ => (n:ZMod 47)) hi
      push_cast at hzero hX hI
      have hF : (442:ZMod 47)*s^3-951*s^2*t-375*s*t^2+442*t^3 = 0 := by
        linear_combination hzero-hX+hI
      by_cases ht : (t:ZMod 47)=0
      · rw [ht] at hF hI
        have hs : (s:ZMod 47)=0 := by
          simpa [show (442:ZMod 47)≠0 by decide] using hF
        simp [hs] at hI
      · let r : ZMod 47 := (s:ZMod 47)/(t:ZMod 47)
        have hr : (s:ZMod 47)=r*(t:ZMod 47) := (div_mul_cancel₀ (s:ZMod 47) ht).symm
        have hbad : (442*r^3-951*r^2-375*r+442)*(t:ZMod 47)^3=0 := by
          rw [hr] at hF
          linear_combination hF
        have noroot : ∀ r : ZMod 47, 442*r^3-951*r^2-375*r+442 ≠ 0 := by decide
        exact (noroot r ((mul_eq_zero.mp hbad).resolve_right (pow_ne_zero 3 ht))).elim
  · rintro ⟨s,t,hv,hx,hi⟩
    exact quadratic_cofactor_iff_thue.mpr ⟨64,253,s,t,by decide,by norm_num,hv,hx,by linear_combination hi⟩

/-- Recover the actual website witnesses from the remaining cubic at u=47:
x=103823*a-1, y=47*v and k=51910*a-1. -/
theorem solution_of_thue_47 {s t : ℤ} {a v : ℕ} (ha : 0<a)
    (hv : s^2-s*t+t^2 = (v:ℤ))
    (hx : 64*(s^3+t^3-3*s*t^2)-253*(3*s*t*(s-t)) = 103823*(a:ℤ)-1)
    (hf : 253*s^3-567*s^2*t-192*s*t^2+253*t^3 = 1) : type_of% @OMA.S_mo_415350.main := by
  let x := 103823*a-1
  let k := 51910*a-1
  have hlin : x+1 = 103823*a := by dsimp [x]; omega
  have h47 : 47 ∣ x+1 := hlin ▸ (show 47 ∣ 103823*a from (by decide : 47 ∣ 103823).trans (dvd_mul_right _ _))
  have hx' := congrArg (fun n : ℕ => (n:ℤ)) hlin
  push_cast at hx'
  have hq := (quadratic_cofactor_51913_iff (v:=v) h47).mpr ⟨s,t,hv,by omega,hf⟩
  have hv' : 0<v := by by_contra! h; simp [show v=0 by omega] at hq
  refine ⟨x,47*v,k,by dsimp [x]; omega,by positivity,by dsimp [k]; omega,by dsimp [x,k]; omega,?_⟩
  rw [cubic_factor, hq, hlin, show x-k=51913*a by dsimp [x,k]; omega]
  ring

/-- A solution to the original website question is equivalent to a binary
cubic taking value 1, together with the original size and linear divisibility
conditions on its two Eisenstein coordinates. -/
theorem target_iff_thue : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ A B s t : ℤ, ∃ u : ℕ,
      let M := A^2-A*B+B^2
      let V := s^2-s*t+t^2
      let X := A*(s^3+t^3-3*s*t^2)-B*(3*s*t*(s-t))
      0 ≤ B ∧ 2 ≤ X ∧ 1 < V ∧ B*s^3+3*(A-B)*s^2*t-3*A*s*t^2+B*t^3 = 1 ∧
        M < (u:ℤ)^3 ∧ u^3 ∣ (X.toNat+1)*Nat.gcd 3 M.toNat := by
  constructor
  · intro h
    obtain ⟨x,m,u,v,hx,hv,hq,hu,hsmall⟩ := target_iff_quadratic_cofactor.mp h
    obtain ⟨A,B,s,t,hB,hM,hV,hX,hF⟩ := quadratic_cofactor_iff_thue.mp hq
    refine ⟨A,B,s,t,u,?_⟩
    dsimp only
    rw [hM,hV,← hX]
    exact ⟨hB,by exact_mod_cast hx,by exact_mod_cast hv,hF,by exact_mod_cast hsmall,by simpa using hu⟩
  · rintro ⟨A,B,s,t,u,h⟩
    let M := A^2-A*B+B^2
    let V := s^2-s*t+t^2
    let X := A*(s^3+t^3-3*s*t^2)-B*(3*s*t*(s-t))
    obtain ⟨hB,hx,hv,hF,hsmall,hu⟩ := h
    have hX : (X.toNat:ℤ)=X := Int.toNat_of_nonneg (by change 0 ≤ A*(s^3+t^3-3*s*t^2)-B*(3*s*t*(s-t)); omega)
    have hV : (V.toNat:ℤ)=V := Int.toNat_of_nonneg (by change 0 ≤ s^2-s*t+t^2; omega)
    have hM : (M.toNat:ℤ)=M := Int.toNat_of_nonneg (by dsimp [M]; nlinarith only [sq_nonneg (2*A-B),sq_nonneg B])
    apply target_iff_quadratic_cofactor.mpr
    refine ⟨X.toNat,M.toNat,u,V.toNat,?_,?_,quadratic_cofactor_iff_thue.mpr
      ⟨A,B,s,t,hB,hM.symm,hV.symm,hX,hF⟩,hu,?_⟩
    · exact_mod_cast (show (2:ℤ) ≤ X.toNat by rw [hX]; exact hx)
    · exact_mod_cast (show (1:ℤ) < V.toNat by rw [hV]; exact hv)
    · exact_mod_cast (show (M.toNat:ℤ) < (u:ℤ)^3 by rw [hM]; exact hsmall)

/-- With the Thomas–Mignotte classification of the simplest cubic equations
as input, the entire family B=1 is impossible for a website witness. The
hypothesis is the specialization to nonnegative parameters divisible by 3 of
the list in Hoshi, https://arxiv.org/abs/0810.3374, p. 1. -/
theorem large_thue_coordinate_of_simplest_cubics
    (classification : ∀ n a b : ℤ, 0 ≤ n → 3 ∣ n →
      a^3-n*a^2*b-(n+3)*a*b^2-b^3 = 1 →
      1 < a^2+a*b+b^2 → n = 0 ∧ a^2+a*b+b^2 = 7)
    {x m u v : ℕ} (hx : 2 ≤ x) (hv : 1 < v) (hq : x^2-x+1 = m*v^3)
    (hu : u^3 ∣ (x+1)*Nat.gcd 3 m) (hsmall : m < u^3) :
    ∃ A B s t : ℤ, 17 ≤ B ∧ A^2-A*B+B^2 = (m:ℤ) ∧ s^2-s*t+t^2 = (v:ℤ) ∧
      (x:ℤ) = A*(s^3+t^3-3*s*t^2)-B*(3*s*t*(s-t)) ∧
      B*s^3+3*(A-B)*s^2*t-3*A*s*t^2+B*t^3 = 1 := by
  obtain ⟨A,B,s,t,hB,hM,hV,hX,hF⟩ := quadratic_cofactor_iff_thue.mp hq
  refine ⟨A,B,s,t,?_,hM,hV,hX,hF⟩
  have hmod := thue_coordinate_mod_eighteen hF
  by_contra! hlow
  obtain rfl : B = 1 := by omega
  have hv' : (1:ℤ) < v := by exact_mod_cast hv
  have special : (A=0 ∨ A=1) ∧ v=7 := by
    by_cases ha : 1 ≤ A
    · obtain ⟨hn,hnorm⟩ := classification (3*(A-1)) s (-t)
        (by omega) ⟨A-1,rfl⟩ (by linear_combination hF) (by nlinarith only [hv',hV])
      exact ⟨Or.inr (by omega), by nlinarith only [hV,hnorm]⟩
    · obtain ⟨hn,hnorm⟩ := classification (3*(-A)) t (-s)
        (by omega) ⟨-A,rfl⟩ (by linear_combination hF) (by nlinarith only [hv',hV])
      exact ⟨Or.inl (by omega), by nlinarith only [hV,hnorm]⟩
  obtain ⟨hA,rfl⟩ := special
  obtain rfl : m = 1 := by rcases hA with rfl|rfl <;> norm_num at hM <;> omega
  have he := congrArg (fun a : ℕ => (a : ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at he
  have hxroot : ((x:ℤ)-19)*((x:ℤ)+18)=0 := by linear_combination he
  obtain rfl : x=19 := by rcases mul_eq_zero.mp hxroot with h|h <;> omega
  have hd : u^3 ∣ 20 := by simpa using hu
  have upper := Nat.le_of_dvd (by decide : 0 < 20) hd
  have hu3 : u < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
  · exact (by decide : ¬ 1 < (0:ℕ)^3) hsmall
  · exact (by decide : ¬ 1 < (1:ℕ)^3) hsmall
  · exact (by decide : ¬ (2:ℕ)^3 ∣ 20) hd

private theorem cube_mod_nine_of_one_mod_three {v : ℕ} (hvmod : v%3=1) :
    (v:ZMod 9)^3 = 1 := by
  rcases (show v%9 = 1 ∨ v%9 = 4 ∨ v%9 = 7 by omega) with h|h|h <;>
    rw [← ZMod.natCast_mod v 9, h] <;> decide

/-- If 3 is a cube at every prime of the cofactor and the cofactor is prime
to 3, the quadratic factor forces the cofactor to be 1 modulo 9. -/
theorem cofactor_mod_nine_of_three_cube {x m v : ℕ} (hq : x^2-x+1 = m*v^3)
    (hm₃ : ¬ 3 ∣ m) (hc : ∀ p : ℕ, p.Prime → p ∣ m → ∃ t : ZMod p, t^3 = 3) :
    m%9 = 1 := by
  have hmQ : m ∣ x^2-x+1 := ⟨v^3,hq⟩
  have hvQ : v^3 ∣ x^2-x+1 := ⟨m, by simpa only [mul_comm] using hq⟩
  have hvmod := quadratic_cube_base_mod_three hvQ
  have hx := norm_mod_nine_of_reps hq hvmod (fun p hp hpm => by
    obtain ⟨z,hz,hi⟩ := cubic_prime_norm hp
      (quadratic_prime_mod_three hp (fun he => hm₃ (he ▸ hpm)) (hpm.trans hmQ))
    exact ⟨z,hz,hi (hc p hp hpm)⟩) (cube_base_prime_norms hvQ)
  have hq' := congrArg (fun n : ℕ => (n:ZMod 9)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hq'
  have hv₉ := cube_mod_nine_of_one_mod_three hvmod
  have hx₉ : (x:ZMod 9)^2-x+1 = 1 := by
    rcases hx with h|h <;> rw [← ZMod.natCast_mod x 9,h] <;> decide
  rw [hx₉,hv₉,mul_one] at hq'
  simpa [show (1:ZMod 9).val = 1 by decide] using congrArg ZMod.val hq'.symm

/-- A reciprocal quotient with a nonramified cofactor different from 1
modulo 9 cannot be a signed cube, for any choice of residue representative. -/
theorem reciprocal_quotient_not_cube {x u v m : ℕ} {r q : ℤ}
    (hq : x^2-x+1 = m*v^3) (hm₃ : ¬ 3 ∣ m) (hm₉ : m%9 ≠ 1)
    (hr : (m:ℤ)*r = q*(u:ℤ)^3+3) : ¬ ∃ j : ℤ, q = j^3 := by
  rintro ⟨j,rfl⟩
  apply hm₉
  apply cofactor_mod_nine_of_three_cube hq hm₃
  intro p _ hpm
  have h := congrArg (fun n : ℤ => (n:ZMod p)) hr
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_mul] at h
  exact ⟨-(j:ZMod p)*u, by linear_combination h⟩

/-- For any quadratic cofactor, an equality w³ = a*m + 3 restricts the
coefficient modulo 9, including when the cofactor itself is a multiple of 3. -/
theorem cubic_multiple_cofactor_mod_nine {x v m : ℕ} {a w : ℤ}
    (hq : x^2-x+1 = m*v^3) (hw : w^3 = a*m+3) :
    (a:ZMod 9) ∈ ({5,6,7,8} : Finset (ZMod 9)) := by
  by_cases hm₃ : 3 ∣ m
  · obtain ⟨b,rfl⟩ := hm₃
    have hvQ : v^3 ∣ x^2-x+1 := ⟨3*b,by simpa only [mul_comm] using hq⟩
    have hv₉ := cube_mod_nine_of_one_mod_three (quadratic_cube_base_mod_three hvQ)
    have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr
      (show 3 ∣ x^2-x+1 by rw [hq]; exact (dvd_mul_right 3 b).trans (dvd_mul_right _ _))
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hz
    have roots : ∀ t : ZMod 3, t^2-t+1 = 0 → t = 2 := by decide
    have hx : x%3 = 2 := by
      simpa [show (2:ZMod 3).val = 2 by decide] using congrArg ZMod.val (roots _ hz)
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, x=3*n+2 := ⟨x/3,by omega⟩
    have hq' := congrArg (fun t : ℕ => (t:ℤ)) hq
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) (3*n+2))] at hq'
    have h₁ : 3*(n:ℤ)^2+3*n+1 = b*(v:ℤ)^3 := by nlinarith only [hq']
    push_cast at hw
    have hwd : (3:ℤ) ∣ w^3 := ⟨a*b+1,by rw [hw]; ring⟩
    obtain ⟨j,hj⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow hwd
    rw [hj] at hw
    change (3*j)^3 = a*(3*(b:ℤ))+3 at hw
    have h₂ : a*b+1 = 9*j^3 := by nlinarith only [hw]
    have h₁₉ := congrArg (fun t : ℤ => (t:ZMod 9)) h₁
    have h₂₉ := congrArg (fun t : ℤ => (t:ZMod 9)) h₂
    push_cast at h₁₉ h₂₉
    rw [hv₉, mul_one] at h₁₉
    rw [show (9:ZMod 9)=0 by decide,zero_mul,← h₁₉] at h₂₉
    exact (by decide : ∀ a n : ZMod 9, a*(3*n^2+3*n+1)+1 = 0 →
      a ∈ ({5,6,7,8} : Finset (ZMod 9))) _ _ h₂₉
  · have hm₉ := cofactor_mod_nine_of_three_cube hq hm₃ (fun p _ hpm => by
      have h := congrArg (fun t : ℤ => (t:ZMod p)) hw
      push_cast at h
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm,mul_zero,zero_add] at h
      exact ⟨(w:ZMod p),h⟩)
    have h := congrArg (fun t : ℤ => (t:ZMod 9)) hw
    push_cast at h
    rw [← ZMod.natCast_mod m 9,hm₉, Nat.cast_one, mul_one] at h
    exact (by decide : ∀ w a : ZMod 9, w^3 = a+3 →
      a ∈ ({5,6,7,8} : Finset (ZMod 9))) _ _ h

/-- The reciprocal residue -2 forces u³=2m+3, excluded by the
cofactor coefficient test. -/
theorem no_reciprocal_neg_two {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3) :
    ¬ (u:ℤ)^3 ∣ (v:ℤ)^3+2 := by
  intro hr
  have hdiv : (u:ℤ)^3 ∣ 2*m+3 := by
    rw [show (2:ℤ)*m+3 = m*((v:ℤ)^3+2)-((m:ℤ)*v^3-3) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hr _) (reciprocal_cofactor_congruence hu hq)
  obtain ⟨k,hk⟩ := hdiv
  have hmu : (m:ℤ) < (u:ℤ)^3 := by exact_mod_cast hsmall
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hu' : (1:ℤ) < (u:ℤ)^3 := by omega
  have hkpos : 0 < k := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (u:ℤ)^3) hn
    omega
  have hkle : k ≤ 2 := by
    by_contra! hh
    have hi := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) (by omega : 0 ≤ (u:ℤ)^3)
    nlinarith only [hk,hi,hmu,hu']
  have he : (u:ℤ)^3 = 2*m+3 := by
    interval_cases k <;> norm_num at hk <;> omega
  exact (by decide : ((2:ℤ):ZMod 9) ∉ ({5,6,7,8} : Finset (ZMod 9)))
    (cubic_multiple_cofactor_mod_nine hq he)

/-- The positive residue 2 leaves a single family of cofactors. In it the
linear cube is -1 modulo 9 and the quadratic cofactor is 1 modulo 9. -/
theorem reciprocal_two_cofactor {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3)
    (hr : (u:ℤ)^3 ∣ (v:ℤ)^3-2) : 2*m = u^3+3 ∧ m%9=1 ∧ u^3%9=8 := by
  have hdiv : (u:ℤ)^3 ∣ 2*m-3 := by
    rw [show (2:ℤ)*m-3 = ((m:ℤ)*v^3-3)-m*((v:ℤ)^3-2) by ring]
    exact dvd_sub (reciprocal_cofactor_congruence hu hq) (dvd_mul_of_dvd_right hr _)
  obtain ⟨k,hk⟩ := hdiv
  have hmu : (m:ℤ) < (u:ℤ)^3 := by exact_mod_cast hsmall
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hu' : (1:ℤ) < (u:ℤ)^3 := by omega
  have hk₀ : 0 ≤ k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : 0 ≤ (u:ℤ)^3)
    nlinarith only [this,hk,hu',hm']
  have hk₁ : k ≤ 1 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (by omega : 0 ≤ (u:ℤ)^3)
    nlinarith only [this,hk,hmu]
  have hrel : 2*(m:ℤ) = (u:ℤ)^3+3 := by
    interval_cases k <;> norm_num at hk <;> omega
  have he : 2*m = u^3+3 := by exact_mod_cast hrel
  have hvQ : v^3 ∣ x^2-x+1 := ⟨m,by simpa only [mul_comm] using hq⟩
  have hvmod := quadratic_cube_base_mod_three hvQ
  have hm₃ : ¬ 3 ∣ m := by
    intro h
    have h₁ : (3:ℤ) ∣ (u:ℤ)^3 := by
      rw [show (u:ℤ)^3 = 2*m-3 by omega]
      exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast h : (3:ℤ) ∣ m) _) dvd_rfl
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (h₁.trans hr)
    push_cast at hz
    rw [← ZMod.natCast_mod v 3,hvmod] at hz
    exact (by decide : ((1:ℕ):ZMod 3)^3-2 ≠ 0) hz
  have hm₉ := cofactor_mod_nine_of_three_cube hq hm₃ (fun p _ hp => by
    have h := congrArg (fun n : ℕ => (n:ZMod p)) he
    push_cast at h
    rw [(ZMod.natCast_eq_zero_iff m p).mpr hp, mul_zero] at h
    exact ⟨-(u:ZMod p), by linear_combination h⟩)
  have hmod := congrArg (·%9) he
  change (2*m)%9 = (u^3+3)%9 at hmod
  rw [Nat.mul_mod, hm₉,Nat.add_mod] at hmod
  exact ⟨he,hm₉,by omega⟩

/-- The first linear cube base left by the prime restrictions in the
positive residue 2 branch is 47. All possible bases are 11 modulo 12. -/
theorem reciprocal_two_base_conditions {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3)
    (hr : (u:ℤ)^3 ∣ (v:ℤ)^3-2) : u%12=11 ∧ 47 ≤ u := by
  obtain ⟨he,_,hu₉⟩ := reciprocal_two_cofactor hu hm hsmall hq hr
  have blocked (p : ℕ) (hp : p.Prime) (hmod : p%3=2) (hd : p∣m) : False := by
    have := quadratic_prime_mod_three hp (by omega) (hd.trans (show m∣x^2-x+1 from ⟨_,hq⟩))
    omega
  have hm₂ : ¬ 2 ∣ m := blocked 2 Nat.prime_two (by decide)
  have h4 := congrArg (fun n : ℕ => (n:ZMod 4)) he
  push_cast at h4
  have hm₄ : (2:ZMod 4)*m=2 := by
    rcases (show m%4=1 ∨ m%4=3 by omega) with h|h <;> rw [← ZMod.natCast_mod m 4,h] <;> decide
  rw [hm₄] at h4
  have hu₄' := (by decide : ∀ t : ZMod 4, 2=t^3+3 → t=3) _ h4
  have hu₄ : u%4=3 := by simpa [show (3:ZMod 4).val=3 by decide] using congrArg ZMod.val hu₄'
  rw [Nat.pow_mod u] at hu₉
  have hu₃ := (by decide : ∀ i : Fin 9, (i:ℕ)^3%9=8 → (i:ℕ)%3=2)
    ⟨u%9,Nat.mod_lt _ (by decide)⟩ hu₉
  change u%9%3=2 at hu₃
  have hu₁₂ : u%12=11 := by omega
  refine ⟨hu₁₂,?_⟩
  by_contra! hlow
  rcases (show u=11 ∨ u=23 ∨ u=35 by omega) with rfl|rfl|rfl <;> norm_num at he
  · exact blocked 23 (by decide) (by decide) (by rw [show m=667 by omega]; decide)
  · exact blocked 5 (by decide) (by decide) (by rw [show m=6085 by omega]; decide)
  · exact blocked 11 (by decide) (by decide) (by rw [show m=21439 by omega]; decide)

/-- The unconditional PARI/GP computation
`thue(thueinit(253*x^3-567*x^2-192*x+253,1),1) = []` excludes this
branch. Lean verifies the implication to the exact equation passed to PARI. -/
theorem reciprocal_two_at_47_forces_thue {x v m : ℕ} (hu : 47^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hm : 0 < m) (hsmall : m < 47^3) (hq : x^2-x+1 = m*v^3)
    (hr : (47:ℤ)^3 ∣ (v:ℤ)^3-2) : ∃ s t : ℤ, thue51913 s t = 1 := by
  have he := (reciprocal_two_cofactor (u:=47) hu hm hsmall hq hr).1
  norm_num at he
  exact thue51913_of_quadratic_cofactor ((show m=51913 by omega) ▸ hq)

/-- The residue 2 cannot occur for u=59, whatever the sizes of x and v. -/
theorem no_reciprocal_two_at_59 {x v m : ℕ} (hu : 59^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hm : 0 < m) (hsmall : m < 59^3) (hq : x^2-x+1 = m*v^3) :
    ¬ (59:ℤ)^3 ∣ (v:ℤ)^3-2 := by
  intro hr
  have he := (reciprocal_two_cofactor (u:=59) hu hm hsmall hq hr).1
  norm_num at he
  exact no_quadratic_cofactor_102691 x v ((show m=102691 by omega) ▸ hq)

/-- Neither of the two unit residues for the quadratic cube can occur. -/
theorem no_reciprocal_unit_residues {x u v m : ℕ} (hu : u^3 ∣ (x+1)*Nat.gcd 3 (x+1))
    (hv : 1 < v) (hm : 0 < m) (hsmall : m < u^3) (hq : x^2-x+1 = m*v^3) :
    (¬ (u:ℤ)^3 ∣ (v:ℤ)^3-1) ∧ (¬ (u:ℤ)^3 ∣ (v:ℤ)^3+1) := by
  obtain ⟨hpos,hneg⟩ := reciprocal_unit_classes hu hv hm hsmall hq
  refine ⟨hpos, fun hn => ?_⟩
  have hsum : (u:ℤ)^3 = 1*(m:ℤ)+3 := by
    rw [one_mul]
    exact_mod_cast (hneg hn).symm
  exact (by decide : ((1:ℤ):ZMod 9) ∉ ({5,6,7,8} : Finset (ZMod 9)))
    (cubic_multiple_cofactor_mod_nine hq hsum)

/-- Retain the exact website assertion while excluding the reciprocal residues
+1, -1 and -2, with no bound on the variables. -/
theorem target_iff_avoids_small_reciprocal_residues : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ x m u v : ℕ, 2 ≤ x ∧ 1 < v ∧ x^2-x+1 = m*v^3 ∧
      u^3 ∣ (x+1)*Nat.gcd 3 m ∧ m < u^3 ∧
      (¬ (u:ℤ)^3 ∣ (v:ℤ)^3-1) ∧ (¬ (u:ℤ)^3 ∣ (v:ℤ)^3+1) ∧ (¬ (u:ℤ)^3 ∣ (v:ℤ)^3+2) := by
  constructor
  · rintro ⟨x,y,k,_,_,hk,hkx,he⟩
    have hx : 2 ≤ x := by omega
    obtain ⟨a,b,u,v,_,_,_,ha,hq,hv,hsmall,_⟩ :=
      multiplier_factorization hx (show x-k < x by omega) he
    let e := Nat.gcd 3 (x+1)
    have hu : u^3 ∣ (x+1)*e := ⟨a, by simpa only [mul_comm] using ha⟩
    change x^2-x+1 = (e*b)*v^3 at hq
    have hm : 0 < e*b := by by_contra! hn; simp [show e*b=0 by omega] at hq
    obtain ⟨hpos,hneg⟩ := no_reciprocal_unit_residues hu hv hm hsmall hq
    exact ⟨x,e*b,u,v,hx,hv,hq,hu.trans (Nat.mul_dvd_mul_left _
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_right e b))), hsmall,
      hpos,hneg,no_reciprocal_neg_two hu hm hsmall hq⟩
  · rintro ⟨x,m,u,v,hx,hv,hq,hu,hm,_⟩
    exact target_iff_quadratic_cofactor.mpr ⟨x,m,u,v,hx,hv,hq,hu,hm⟩

/-- The short Weierstrass equation `Y² = X³ - 3 A X - B`. -/
def freyCurve (A B : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, -3*A, -B⟩

private theorem freyCurve_invariants (A B : ℤ) :
    (freyCurve A B).Δ = 432*(4*A^3-B^2) ∧ (freyCurve A B).c₄ = 144*A := by
  constructor <;> dsimp [freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

/-- A website solution gives a curve of discriminant `-432*d²` and
`j = -6912*x³*(x³+1)`. We clear the discriminant in the formula for `j`
so the equality is over the integers. -/
theorem direct_frey_invariants {x y d : ℤ} (h : x^3+1 = d*y^3) :
    let E := freyCurve (d*x*y) (d*(2*x^3+1))
    E.Δ = -432*d^2 ∧ E.c₄^3 = (-6912*x^3*(x^3+1))*E.Δ := by
  obtain ⟨hΔ, hc⟩ := freyCurve_invariants (d*x*y) (d*(2*x^3+1))
  have hd : (freyCurve (d*x*y) (d*(2*x^3+1))).Δ = -432*d^2 := by
    rw [hΔ]; linear_combination (-1728*d^2*x^3)*h
  exact ⟨hd, by rw [hc, hd, h]; ring⟩

/-- Every quadratic candidate gives a curve of discriminant `(36*m)²`
with `j = 2304*(x²-x+1)`. In particular it has good reduction at every
prime away from `6*m`. -/
theorem quadratic_frey_invariants {x v m : ℤ} (h : x^2-x+1 = m*v^3) :
    let E := freyCurve (m*v) (m*(2*x-1))
    E.Δ = (36*m)^2 ∧ E.c₄^3 = (2304*(x^2-x+1))*E.Δ := by
  obtain ⟨hΔ, hc⟩ := freyCurve_invariants (m*v) (m*(2*x-1))
  have hd : (freyCurve (m*v) (m*(2*x-1))).Δ = (36*m)^2 := by
    rw [hΔ]; linear_combination (-1728*m^2)*h
  exact ⟨hd, by rw [hc, hd, h]; ring⟩

/-- Distinct `x ≥ 2` passing the quadratic `j`-invariant filter in
von Känel and Matschke's table `curves_maxNS_1000.txt`. -/
def quadraticFreyInputs : Finset ℕ :=
  {2,3,4,5,6,7,8,9,10,11,12,13,14,17,19,20,23,31,32,68,362,1037}

set_option maxRecDepth 12000 in
private theorem frey_inputs_fail {x y d : ℕ} (hx : x ∈ quadraticFreyInputs) (hdx : d < x)
    (he : x^3+1 = d*y^3) : False := by
  have hbig := linear_square_lt_witness_cube hdx he
  have hd : 0 < d := by by_contra! h; simp [show d = 0 by omega] at he
  have hdvd : y^3 ∣ x^3+1 := ⟨d, by simpa only [mul_comm] using he⟩
  have hmax : ∀ n ∈ quadraticFreyInputs, n ≤ 1037 := by decide
  have hy : y < 1038 := by
    by_contra! hn
    have h₁ := Nat.pow_le_pow_left hn 3
    have h₂ := Nat.pow_le_pow_left (hmax x hx) 3
    have h₃ := Nat.le_mul_of_pos_left (y^3) hd
    omega
  have check : ∀ w : Fin 1038, ∀ n ∈ quadraticFreyInputs,
      (w.val)^3 ∣ n^3+1 → (w.val)^3 ≤ (n+1)^2 := by decide
  exact (not_lt_of_ge (check ⟨y, hy⟩ x hx hdvd)) hbig

/-- The external classification hypothesis is the quadratic `j` filter
of the published table of good reduction outside sets of prime product
at most 1000 (https://bmatschke.github.io/solving-classical-diophantine-equations/).
For an integral model, bad primes are among the prime divisors of its
discriminant. The model construction, support calculation, and the
exclusion of all the surviving `x` are checked here. -/
theorem multiplier_prime_support_of_table
    (table : ∀ (E : WeierstrassCurve ℤ) (x : ℕ), 2 ≤ x → E.Δ ≠ 0 →
      E.Δ.natAbs.primeFactors.prod id ≤ 1000 →
      E.c₄^3 = 2304*((x : ℤ)^2-x+1)*E.Δ → x ∈ quadraticFreyInputs)
    {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x) (he : x^3+1 = d*y^3) :
    ∃ a b : ℕ, d = a*b ∧ a.Coprime b ∧ 1000 < (6*b).primeFactors.prod id ∧
      ∀ p : ℕ, p.Prime → p ∣ b → p%3 = 1 := by
  obtain ⟨a, b, u, v, hd, hab, _, _, hq, _, _, hpr⟩ := multiplier_factorization hx hdx he
  let e := Nat.gcd 3 (x+1)
  let m := e*b
  let E := freyCurve ((m : ℤ)*v) ((m : ℤ)*(2*x-1))
  have hqz := congrArg (fun n : ℕ => (n : ℤ)) hq
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at hqz
  change (x : ℤ)^2-x+1 = m*(v : ℤ)^3 at hqz
  obtain ⟨hΔ, hj⟩ := quadratic_frey_invariants hqz
  change E.Δ = (36*(m : ℤ))^2 at hΔ
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hq
  have heg : e = 1 ∨ e = 3 := (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 3))
    (Nat.pos_of_ne_zero hb)
  have hsup : E.Δ.natAbs.primeFactors = (6*b).primeFactors := by
    rw [hΔ, Int.natAbs_pow, Int.natAbs_mul, Nat.primeFactors_pow _ (by decide)]
    change (36*(e*b)).primeFactors = (6*b).primeFactors
    rcases heg with hg | hg
    · rw [hg, one_mul, Nat.primeFactors_mul (by decide) hb, Nat.primeFactors_mul (by decide) hb,
        show (36 : ℕ).primeFactors = (6 : ℕ).primeFactors from Nat.primeFactors_pow 6 (by decide : 2 ≠ 0)]
    · rw [hg, show 36*(3*b) = 108*b by ring, Nat.primeFactors_mul (by decide) hb,
        Nat.primeFactors_mul (by decide) hb]
      have hfac : (108 : ℕ).primeFactors = (6 : ℕ).primeFactors := by
        rw [show (108 : ℕ) = 2^2*3^3 by decide, show (6 : ℕ) = 2*3 by decide,
          Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_pow _ (by decide : 3 ≠ 0)]
      rw [hfac]
  refine ⟨a, b, hd, hab, ?_, hpr⟩
  by_contra! hsmall
  exact frey_inputs_fail (table E x hx (by rw [hΔ]; positivity) (hsup ▸ hsmall) hj) hdx he

/-- When the full value `r²-r+1` is the proposed quadratic cube base,
this is `3*(x+1)` in the lift with index `t`. -/
def liftedLinear (t r : ℤ) : ℤ := t*(r^2-r+1)^3 + quadraticLift r + 3

private theorem lifted_cube_gap {t r : ℤ} (ht : t = 1 ∨ t = 2 ∨ t = 8)
    (hr : r ≤ -50 ∨ 50 ≤ r) :
    let A := 9*t^2*(r^2-r+1) + 3*t*(2*r-1) - 4
    (A-1)^3 < 729*t^5*liftedLinear t r ∧ 729*t^5*liftedLinear t r < (A+1)^3 := by
  rcases hr with hr | hr
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℤ, 0 ≤ n ∧ r = -50-n := ⟨-50-r, by omega, by ring⟩
    rcases ht with rfl | rfl | rfl <;> constructor <;> apply sub_pos.mp <;>
      dsimp [liftedLinear, quadraticLift] <;> ring_nf <;> positivity
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℤ, 0 ≤ n ∧ r = 50+n := ⟨r-50, by omega, by ring⟩
    rcases ht with rfl | rfl | rfl <;> constructor <;> apply sub_pos.mp <;>
      dsimp [liftedLinear, quadraticLift] <;> ring_nf <;> positivity

set_option maxRecDepth 12000 in
/-- For each of these lift indices, the linear numerator divided by its
leading coefficient is never a rational cube. Clearing its denominator
gives the integral equation below. The outer ranges fall strictly
between cubes; the bounded remainder is checked by integer cube roots. -/
theorem lifted_linear_not_cube {t : ℤ} (ht : t = 1 ∨ t = 2 ∨ t = 8) (r z : ℤ) :
    z^3 ≠ t^2*liftedLinear t r := by
  intro hz
  by_cases hr : r ≤ -50 ∨ 50 ≤ r
  · obtain ⟨hlo, hhi⟩ := lifted_cube_gap ht hr
    have hw : (9*t*z)^3 = 729*t^5*liftedLinear t r := by
      linear_combination (729*t^3)*hz
    rw [← hw] at hlo hhi
    have h₁ := (show Odd 3 by decide).pow_lt_pow.mp hlo
    have h₂ := (show Odd 3 by decide).pow_lt_pow.mp hhi
    have heq : 9*t*z = 9*t^2*(r^2-r+1)+3*t*(2*r-1)-4 := by omega
    exact (by decide : ¬ (3 : ℤ) ∣ 4) ⟨3*t^2*(r^2-r+1)+t*(2*r-1)-3*t*z, by
      linear_combination heq⟩
  · let test (s j : ℤ) := let w := (j^2*liftedLinear j s).natAbs; (Nat.nthRoot 3 w)^3 ≠ w
    have check : ∀ n : Fin 99, test ((n.val : ℤ)-49) 1 ∧ test ((n.val : ℤ)-49) 2 ∧
        test ((n.val : ℤ)-49) 8 := by decide
    let n : Fin 99 := ⟨(r+49).toNat, by omega⟩
    have hn : (n.val : ℤ)-49 = r := by dsimp [n]; omega
    obtain ⟨h₁, h₂, h₈⟩ := hn ▸ check n
    have hbad : test r t := ht.elim (fun h => h ▸ h₁)
      (fun h => h.elim (fun h => h ▸ h₂) (fun h => h ▸ h₈))
    simp [test, ← hz, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at hbad

/-- If the two sides of the factorization give this lift, their two
coefficients cannot combine to a cube. In the branch `3 ∣ x+1` this
excludes `(t,a) = (1,1), (1,8), (2,2), (8,1)` for every integer `r`. -/
theorem lifted_linear_obstruction {r t a u x : ℤ} (ht : t = 1 ∨ t = 2 ∨ t = 8)
    (hlift : 3*(x+1) = liftedLinear t r) (hlin : 3*(x+1) = a*u^3) :
    ¬ ∃ b : ℤ, b^3 = t^2*a := by
  rintro ⟨b, hb⟩
  apply lifted_linear_not_cube ht r (b*u)
  rw [mul_pow, hb, mul_assoc, ← hlin, hlift]

/-- The integral coordinates used in the Mordell tables for a fixed `m`.
Here `z = x-1`, so the quadratic factor is `z²+z+1`. -/
theorem mordell_coordinates (z v : ℕ) {m : ℕ} (hm : 0 < m) :
    (4*m*(2*z+1))^2 + 48*m^2 = (4*m*v)^3 ↔ z^2+z+1 = m*v^3 := by
  calc
    _ ↔ 64*m^2*(z^2+z+1) = 64*m^2*(m*v^3) := by
      rw [show (4*m*(2*z+1))^2 + 48*m^2 = 64*m^2*(z^2+z+1) by ring,
        show (4*m*v)^3 = 64*m^2*(m*v^3) by ring]
    _ ↔ _ := Nat.mul_right_inj (by positivity)

/-- An integer point on `T² = 4 Z³ + d²` recovers the website witness
when `T = d(2x³+1)` and `d*x` divides `Z`. Here `Z = d*x*y`. -/
theorem target_iff_square_mordell_point : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ d Z T x : ℕ, 0 < d ∧ d < x ∧ T^2 = 4*Z^3+d^2 ∧
      T = d*(2*x^3+1) ∧ d*x ∣ Z := by
  constructor
  · rintro ⟨x, y, k, _, _, hk, hkx, he⟩
    let d := x-k
    change x^3+1 = d*y^3 at he
    refine ⟨d, d*x*y, d*(2*x^3+1), x, by dsimp [d]; omega, by dsimp [d]; omega,
      ?_, rfl, dvd_mul_right _ _⟩
    linear_combination (4*d^2*x^3)*he
  · rintro ⟨d, Z, T, x, hd, hdx, hT, rfl, y, rfl⟩
    have hx : 0 < x := by omega
    have he : x^3+1 = d*y^3 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*d^2*x^3 by positivity)
      linear_combination hT
    have hy : 0 < y := by by_contra! h; simp [show y = 0 by omega] at he
    exact ⟨x, y, x-d, hx, hy, by omega, by omega, by simpa only [show x-(x-d) = d by omega] using he⟩

private theorem table_cofactor_bound
    (table : ∀ x m v : ℕ, 2 ≤ x → 1 < v → m ≤ 456 → x^2-x+1 = m*v^3 →
      x = 19 ∨ x = 325 ∨ x = 362)
    {x m u v : ℕ} (hx : 2 ≤ x) (hv : 1 < v) (hm : x^2-x+1 = m*v^3)
    (hu : u^3 ∣ (x+1)*Nat.gcd 3 m) (hsmall : m < u^3) : 456 < m := by
  by_contra! hle
  have hrow := table x m v hx hv hle hm
  have hd : u^3 ∣ 3*(x+1) := by
    rw [mul_comm 3]
    exact hu.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left 3 m))
  have hb := Nat.le_of_dvd (by positivity : 0 < 3*(x+1)) hd
  have hup : u < 11 := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 3
    omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hlow : 1 < u := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 3
    omega
  have check : ∀ w : Fin 11, 1 < (w : ℕ) →
      ¬(w : ℕ)^3 ∣ 60 ∧ ¬(w : ℕ)^3 ∣ 978 ∧ ¬(w : ℕ)^3 ∣ 1089 := by decide
  obtain ⟨h₁, h₂, h₃⟩ := check ⟨u, hup⟩ hlow
  rcases hrow with rfl | rfl | rfl
  · exact h₁ hd
  · exact h₂ hd
  · exact h₃ hd

/-- The finite classification used here comes from the Bennett–Ghadermarzi
tables (https://personal.math.ubc.ca/~bennett/BeGa-data.html).
Their range covers `48*m² ≤ 10⁷`, hence every `m ≤ 456`. In the table take
`X = 4*m*v` and `Y = 4*m*(2*x-1)`. For `x ≥ 2` and `v > 1` the triples
`(x,m,v)` are `(19,1,7)`, `(325,307,7)`, and `(362,381,7)`.
The completeness of that published list is an explicit hypothesis below.
The exclusions of its entries and the equivalence with the website target
are checked in Lean. -/
theorem target_iff_large_cofactor_of_table
    (table : ∀ x m v : ℕ, 2 ≤ x → 1 < v → m ≤ 456 → x^2-x+1 = m*v^3 →
      x = 19 ∨ x = 325 ∨ x = 362) :
    (type_of% @OMA.S_mo_415350.main) ↔ ∃ x m u v : ℕ,
      2 ≤ x ∧ 1 < v ∧ 456 < m ∧ x^2-x+1 = m*v^3 ∧
      u^3 ∣ (x+1)*Nat.gcd 3 m ∧ m < u^3 := by
  constructor
  · intro h
    obtain ⟨x, m, u, v, hx, hv, hm, hu, hsmall⟩ := target_iff_quadratic_cofactor.mp h
    exact ⟨x, m, u, v, hx, hv, table_cofactor_bound table hx hv hm hu hsmall, hm, hu, hsmall⟩
  · rintro ⟨x, m, u, v, hx, hv, _, hm, hu, hsmall⟩
    exact target_iff_quadratic_cofactor.mpr ⟨x, m, u, v, hx, hv, hm, hu, hsmall⟩

/-- The same published table forces a large divisor of the original
multiplier, including for multipliers of arbitrarily large size. Its prime
divisors are all one modulo three and it is coprime to its complement. -/
theorem large_divisor_of_multiplier_of_table
    (table : ∀ x m v : ℕ, 2 ≤ x → 1 < v → m ≤ 456 → x^2-x+1 = m*v^3 →
      x = 19 ∨ x = 325 ∨ x = 362)
    {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x) (he : x^3+1 = d*y^3) :
    ∃ a b : ℕ, d = a*b ∧ a.Coprime b ∧ 152 < b ∧ 456 < Nat.gcd 3 (x+1)*b ∧
      ∀ p : ℕ, p.Prime → p ∣ b → p % 3 = 1 := by
  obtain ⟨a, b, u, v, hd, hab, _, ha, hm, hv, hsmall, hpr⟩ := multiplier_factorization hx hdx he
  let e := Nat.gcd 3 (x+1)
  have he3 : e ∣ 3 := Nat.gcd_dvd_left _ _
  have hu : u^3 ∣ (x+1)*e := ⟨a, by simpa only [mul_comm] using ha⟩
  have h456 := table_cofactor_bound table hx hv hm
    (hu.trans (Nat.mul_dvd_mul_left _ (Nat.dvd_gcd he3 (dvd_mul_right e b)))) hsmall
  have hle := Nat.mul_le_mul_right b (Nat.le_of_dvd (by decide : 0 < 3) he3)
  exact ⟨a, b, hd, hab, by change 456 < e*b at h456; omega, h456, hpr⟩

open Polynomial

/-- Homogeneous numerators of the third intersection with the tangent at
`(a,b)` on a sum-of-two-cubes curve. The common denominator is `a³-b³`. -/
def cubeTangent (a b : ℚ) : ℚ × ℚ :=
  (a*(a^3+2*b^3), -b*(2*a^3+b^3))

theorem cubeTangent_equations (a b : ℚ) :
    (cubeTangent a b).1^3+(cubeTangent a b).2^3 = (a^3+b^3)*(a^3-b^3)^3 ∧
    a^2*(cubeTangent a b).1+b^2*(cubeTangent a b).2 = (a^3+b^3)*(a^3-b^3) := by
  constructor <;> dsimp [cubeTangent] <;> ring

/-- The quadratic factor supplies a second sum of rational cubes, with
signed integral numerators differing in absolute value by at most three. -/
theorem quadratic_cube_sum {x m v : ℕ} (hQ : x^2-x+1 = m*v^3) :
    ((x : ℤ)+1)^3+(2-(x : ℤ))^3 = 9*(m : ℤ)*v^3 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) hQ
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) x)] at h
  linear_combination 9*h

private theorem integral_quartic_root {a b c d : ℤ} {r : ℚ}
    (h : r^4+a*r^3+b*r^2+c*r+d = 0) : ∃ z : ℤ, r = z ∧ z ∣ d := by
  let P : ℤ[X] := X^4+(C a*X^3+C b*X^2+C c*X+C d)
  have hp : P.Monic := monic_X_pow_add (by compute_degree!)
  have hr : aeval r P = 0 := by simpa [P, add_assoc] using h
  obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic hp hr
  exact ⟨z, by simpa using hz, by simpa [P, coeff_zero_eq_eval_zero] using hd⟩

/-- The tangent construction on a sum-of-two-cubes curve never produces a
point with a positive integer as the ratio of its two coordinates. -/
theorem tangent_not_integer_ratio {x : ℕ} (hx : 0 < x) {a b : ℚ} (hab : a ≠ b) :
    (cubeTangent a b).1 ≠ (x : ℚ)*(cubeTangent a b).2 := by
  intro hratio
  by_cases hb : b = 0
  · subst b
    simp [cubeTangent, hab] at hratio
  let r := a/b
  have h : r^4+2*(x : ℚ)*r^3+2*r+x = 0 := by
    dsimp [r]
    field_simp [hb]
    dsimp [cubeTangent] at hratio
    linear_combination hratio
  obtain ⟨z, hr, _⟩ := integral_quartic_root (a := 2*(x : ℤ)) (b := 0)
    (c := 2) (d := (x : ℤ)) (r := r) (by push_cast; linarith only [h])
  rw [hr] at h
  have he : z^4+2*(x : ℤ)*z^3+2*z+x = 0 := by exact_mod_cast h
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have hz : z < 0 := by
    by_contra! hn
    nlinarith [mul_nonneg hx'.le (pow_nonneg hn 3), sq_nonneg (z^2)]
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at he; omega
  have hs : 2 ≤ -z := by omega
  have hf : (-z-2*(x : ℤ))*(2*(-z)^3-1) = 3*(-z) := by linear_combination 2*he
  have hsq : (4 : ℤ) ≤ (-z)^2 := by nlinarith [sq_nonneg (-z-2)]
  have hgt : 3*(-z) < 2*(-z)^3-1 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ -z by omega)]
  have hden : 0 ≤ 2*(-z)^3-1 := by omega
  have hpos : 0 < -z-2*(x : ℤ) := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hden
    omega
  have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -z-2*x by omega) hden
  omega

/-- The point obtained from `x²-x+1 = m*v³` using
`(x+1)³+(2-x)³ = 9*m*v³` has coordinate ratio `(x+1):(2-x)`.
Among all rational tangents, only `x=2` and `x=19` can occur in this way. -/
theorem quadratic_tangent_iff {x : ℕ} (hx : 2 ≤ x) :
    (∃ a b : ℚ, a ≠ b ∧ (2-(x : ℚ))*(cubeTangent a b).1 =
      ((x : ℚ)+1)*(cubeTangent a b).2) ↔ x = 2 ∨ x = 19 := by
  constructor
  · rintro ⟨a, b, hab, hratio⟩
    let r := 3*(a+b)/(a-b)
    have h : r^4+18*r^2-24*(2*(x : ℚ)-1)*r-27 = 0 := by
      dsimp [r]
      field_simp [sub_ne_zero.mpr hab]
      dsimp [cubeTangent] at hratio
      linear_combination 144*hratio
    obtain ⟨z, hr, hd⟩ := integral_quartic_root (a := 0) (b := 18)
      (c := -24*(2*(x : ℤ)-1)) (d := -27) (r := r) (by push_cast; linarith only [h])
    rw [hr] at h
    have he : z^4+18*z^2-24*(2*(x : ℤ)-1)*z-27 = 0 := by exact_mod_cast h
    have hb : z.natAbs ≤ 27 := Int.natAbs_le_of_dvd_ne_zero hd (by decide)
    have ha : (z.natAbs : ℤ) ≤ 27 := by exact_mod_cast hb
    rw [Int.natCast_natAbs] at ha
    obtain ⟨hlo, hhi⟩ := abs_le.mp ha
    interval_cases z <;> norm_num at he <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, 0, by norm_num, by norm_num [cubeTangent]⟩
    · exact ⟨2, 1, by norm_num, by norm_num [cubeTangent]⟩

/-- Neither the ratio `x:1` of a website witness nor its second ratio
`(x+1):(2-x)` can be obtained by taking a rational tangent. -/
theorem witness_avoids_tangents {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x)
    (he : x^3+1 = d*y^3) (a b : ℚ) (hab : a ≠ b) :
    (cubeTangent a b).1 ≠ (x : ℚ)*(cubeTangent a b).2 ∧
      (2-(x : ℚ))*(cubeTangent a b).1 ≠ ((x : ℚ)+1)*(cubeTangent a b).2 := by
  refine ⟨tangent_not_integer_ratio (by omega) hab, ?_⟩
  intro hratio
  have hcases := (quadratic_tangent_iff hx).mp ⟨a, b, hab, hratio⟩
  have hdiv : y^3 ∣ x^3+1 := ⟨d, by simpa only [mul_comm] using he⟩
  have hlarge : x^2 < y^3 := by
    by_contra! hle
    have := Nat.mul_le_mul hdx.le hle
    nlinarith
  have hbound := Nat.le_of_dvd (Nat.succ_pos (x^3)) hdiv
  have hy : y < 20 := by
    by_contra! hy
    have h20 := Nat.pow_le_pow_left hy 3
    rcases hcases with rfl | rfl <;> norm_num at hbound h20 <;> omega
  have check : ∀ v : Fin 20, ((v : ℕ)^3 ∣ 9 → (v : ℕ)^3 ≤ 4) ∧
      ((v : ℕ)^3 ∣ 6860 → (v : ℕ)^3 ≤ 361) := by decide
  obtain ⟨h₂, h₁₉⟩ := check ⟨y, hy⟩
  rcases hcases with rfl | rfl
  · exact (not_lt_of_ge (h₂ hdiv)) hlarge
  · exact (not_lt_of_ge (h₁₉ hdiv)) hlarge

set_option maxRecDepth 24000 in
/-- On `A³+B³ = 36127 W³`, the sum of `(57:47:2)` and twice
`(101:-38:3)` gives the numerators `65387874,-65387873` up to exchange.
They give `x=196163621` and quadratic cube divisor `7081³`. The full
cube-free part of `x³+1` is `787422574666`, which excludes this point. -/
theorem no_witness_at_chord_point : ¬ ∃ y k : ℕ, 0 < (196163621 : ℕ) ∧
    0 < y ∧ 0 < k ∧ k < 196163621 ∧ 196163621^3+1 = (196163621-k)*y^3 := by
  have hs : Squarefree (787422574666 : ℕ) := by
    rw [show (787422574666 : ℕ) = 2*7*13*397*10897979 by decide]
    simp only [Nat.squarefree_mul_iff]
    repeat' apply And.intro
    all_goals first | exact Irreducible.squarefree ((Nat.irreducible_iff_nat_prime _).mpr (by norm_num)) | decide
  have hf : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ 787422574666 := by
    intro p hp h
    have hsq := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans h
    exact hp.ne_one (Nat.isUnit_iff.mp (hs p (by simpa only [pow_two] using hsq)))
  exact fun h => (by decide : ¬ (787422574666 : ℕ) < 196163621)
    ((fixed_x_iff_cubefree_part_lt (x := 196163621) (s := 21243) (by decide) hf).mp h)

/-- For a nonconstant polynomial solution of the cubic identity, the degree of
the coefficient exceeds the degree of the first cube's base. -/
theorem polynomial_degree_obstruction {x d y : ℚ[X]} (hx : 0 < x.natDegree)
    (h : x ^ 3 + 1 = d * y ^ 3) :
    2 * y.natDegree < x.natDegree ∧ 3 * (x.natDegree + 1) ≤ 2 * d.natDegree := by
  have hdeg : (x ^ 3 + 1).natDegree = 3 * x.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
    simp [natDegree_pow, hx]
  have hprod : d * y ^ 3 ≠ 0 := by
    intro hz
    rw [h, hz, natDegree_zero] at hdeg
    omega
  obtain ⟨hd, hy⟩ := mul_ne_zero_iff.mp hprod
  rw [h, natDegree_mul hd hy, natDegree_pow] at hdeg
  have hdiff := congrArg Polynomial.derivative h
  norm_num [derivative_pow, derivative_mul, derivative_add] at hdiff
  have hC : C (3 : ℚ) = (3 : ℚ[X]) := map_natCast C 3
  rw [hC] at hdiff
  -- Eliminate x³ between the identity and its derivative.
  have hdiv : y ^ 2 ∣ (3 : ℚ[X]) * x.derivative := by
    refine ⟨3 * d * y * x.derivative - x * d.derivative * y -
      3 * x * d * y.derivative, ?_⟩
    linear_combination 3 * x.derivative * h - x * hdiff
  have hdiff_ne := derivative_ne_zero.mpr hx.ne'
  have hsmall := natDegree_le_of_dvd hdiv (mul_ne_zero (by norm_num) hdiff_ne)
  rw [natDegree_pow, natDegree_mul (by norm_num) hdiff_ne] at hsmall
  have hthree : (3 : ℚ[X]).natDegree = 0 := by norm_num
  rw [hthree, zero_add] at hsmall
  have hlt := natDegree_derivative_lt hx.ne'
  omega

/-- Among the parameters in Hoshi's Theorem 1.5, Table 1, these are exactly
the positive multiples of three. The polynomial below is Hoshi's cubic.
https://arxiv.org/abs/0810.3374 -/
def HoshiParameterList : Prop :=
  ∀ n a b L : ℤ, 3 ≤ n → 3 ∣ n → 0 < L → L ∣ n^2+3*n+9 →
    a^3-n*a^2*b-(n+3)*a*b^2-b^3 = L → a*b*(a+b) ≠ 0 →
    n = 3 ∨ n = 12 ∨ n = 54 ∨ n = 66

private theorem shanks_at_divisor (table : HoshiParameterList)
    {x : ℕ} (hx : 2 ≤ x) (hxs : x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 19 ∧ x ≠ 23)
    {a b L : ℤ} (hdiv : L ∣ 9*((x:ℤ)^2-x+1))
    (hF : a^3-3*((x:ℤ)-1)*a^2*b-(3*((x:ℤ)-1)+3)*a*b^2-b^3=L) :
    a*b*(a+b) = 0 := by
  by_contra hne
  let n := 3*((x:ℤ)-1)
  have hN : n^2+3*n+9=9*((x:ℤ)^2-x+1) := by dsimp [n]; ring
  have hcases (p q z : ℤ) (hz : 0 < z) (hd : z ∣ n^2+3*n+9)
      (hf : p^3-n*p^2*q-(n+3)*p*q^2-q^3=z) (hn : p*q*(p+q) ≠ 0) : False := by
    have h := table n p q z (by dsimp [n]; omega) ⟨(x:ℤ)-1,rfl⟩ hz hd hf hn
    dsimp [n] at h
    omega
  have hL : L ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdiv
    nlinarith only [hdiv,sq_nonneg (2*(x:ℤ)-1)]
  rcases lt_or_gt_of_ne hL with hneg|hpos
  · apply hcases (-a) (-b) (-L) (by omega) (by simpa [hN] using hdiv)
    · dsimp [n]; linear_combination -hF
    · contrapose! hne
      linear_combination -hne
  · exact hcases a b L hpos (hN ▸ hdiv) hF hne

/-- For a fixed oriented cofactor outside Hoshi's four exceptional abscissas,
every divisor of nine times its norm represented by the binary cubic is
a signed cube. Its real coordinate is that cube times the original x. -/
theorem oriented_divisor_determines_point (table : HoshiParameterList)
    {x : ℕ} (hx : 2 ≤ x) (hxs : x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 19 ∧ x ≠ 23)
    {δ w : QuadraticAlgebra ℤ (-1) (-1)} (hα : (⟨(x:ℤ),1⟩ : Eisen) = δ*w^3)
    (g : QuadraticAlgebra ℤ (-1) (-1)) (hL : (δ*g^3).im ∣ 9*δ.norm) :
    (δ*g^3).re = (x:ℤ)*(δ*g^3).im ∧ ∃ k : ℤ, (δ*g^3).im = k^3 := by
  let β := δ*g^3
  let z := star w*g
  have hn : (x:ℤ)^2-x+1=δ.norm*w.norm^3 := by
    rw [← map_pow, ← map_mul, ← hα, norm_coords]
    simp
  have hw : w.norm ≠ 0 := by
    intro hz
    rw [hz] at hn
    nlinarith only [hn,sq_nonneg (2*(x:ℤ)-1)]
  have hz : (⟨(x:ℤ),1⟩ : Eisen)*z^3 = algebraMap ℤ Eisen (w.norm^3)*β := by
    rw [hα,map_pow,QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp [z,β]
    ring
  have hi := congrArg QuadraticAlgebra.im hz
  have hr := congrArg QuadraticAlgebra.re hz
  change (x:ℤ)*(z^3).im+1*(z^3).re+(-1)*1*(z^3).im =
    w.norm^3*β.im+0*β.re+(-1)*0*β.im at hi
  change (x:ℤ)*(z^3).re+(-1)*1*(z^3).im =
    w.norm^3*β.re+(-1)*0*β.im at hr
  have hd : w.norm^3*β.im ∣ 9*((x:ℤ)^2-x+1) := by
    obtain ⟨j,hj⟩ := hL
    refine ⟨j,?_⟩
    change 9*δ.norm=β.im*j at hj
    rw [hn]
    linear_combination w.norm^3*hj
  have hf : z.re^3-3*((x:ℤ)-1)*z.re^2*(-z.im)-
      (3*((x:ℤ)-1)+3)*z.re*(-z.im)^2-(-z.im)^3=w.norm^3*β.im := by
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul] at hi
    linear_combination hi
  have htriv := shanks_at_divisor table hx hxs hd hf
  have hzero : (z^3).im = 0 := by
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
    linear_combination -3*htriv
  rw [hzero] at hi hr
  constructor
  · apply mul_left_cancel₀ (a:=w.norm^3) (pow_ne_zero _ hw)
    change w.norm^3*β.re=w.norm^3*((x:ℤ)*β.im)
    linear_combination (x:ℤ)*hi-hr
  · have hcube : ∃ r : ℤ, (z^3).re = r^3 := by
      rcases mul_eq_zero.mp htriv with h|h
      · rcases mul_eq_zero.mp h with h|h
        · exact ⟨z.im,by simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,h]⟩
        · have h' : z.im = 0 := by omega
          exact ⟨z.re,by simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,h']⟩
      · have h' : z.re=z.im := by omega
        refine ⟨-z.im,?_⟩
        simp only [pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,h']
        ring
    obtain ⟨r,hr⟩ := hcube
    have hpow : r^3=w.norm^3*β.im := by linear_combination hi-hr
    obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp (show w.norm^3 ∣ r^3 from ⟨_,hpow⟩)
    refine ⟨k, mul_left_cancel₀ (a:=w.norm^3) (pow_ne_zero _ hw) ?_⟩
    change w.norm^3*β.im=w.norm^3*k^3
    rw [← hpow,hk,mul_pow]

/-- Every website witness avoids the four exceptional abscissas. -/
theorem oriented_divisor_determines_witness (table : HoshiParameterList)
    {x y d : ℕ} (hx : 2 ≤ x) (hdx : d < x) (he : x^3+1 = d*y^3)
    {δ w : QuadraticAlgebra ℤ (-1) (-1)} (hα : (⟨(x:ℤ),1⟩ : Eisen) = δ*w^3)
    (g : QuadraticAlgebra ℤ (-1) (-1)) (hL : (δ*g^3).im ∣ 9*δ.norm) :
    (δ*g^3).re = (x:ℤ)*(δ*g^3).im ∧ ∃ k : ℤ, (δ*g^3).im = k^3 := by
  apply oriented_divisor_determines_point table hx _ hα g hL
  have bad : ¬ (x=2 ∨ x=5 ∨ x=19 ∨ x=23) := by
    intro h
    exact frey_inputs_fail (by rcases h with rfl|rfl|rfl|rfl <;> decide) hdx he
  omega

/-- The six units and conjugation account for the possible second
coordinates of two Eisenstein integers of the same prime norm. -/
private theorem second_coordinates_at_prime_norm {p : ℕ} (hp : p.Prime)
    {A B C D : ℤ} (h₁ : A^2-A*B+B^2=(p:ℤ)) (h₂ : C^2-C*D+D^2=(p:ℤ)) :
    D=B ∨ D=-B ∨ D=A ∨ D=-A ∨ D=A-B ∨ D=B-A := by
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have oriented (a b : ℤ) (hpab : a^2-a*b+b^2=(p:ℤ)) (hd : (p:ℤ) ∣ a*D-b*C) :
      D=b ∨ D=-b ∨ D=a ∨ D=-a ∨ D=a-b ∨ D=b-a := by
    obtain ⟨h,hh⟩ := hd
    let K := 2*a*C-a*D-b*C+2*b*D
    have hid : K^2+3*(a*D-b*C)^2=4*(p:ℤ)^2 := by
      dsimp [K]
      linear_combination 4*(C^2-C*D+D^2)*hpab+4*(p:ℤ)*h₂
    have hdK : (p:ℤ) ∣ K^2 := ⟨4*(p:ℤ)-3*p*h^2,by
      rw [hh] at hid
      linear_combination hid⟩
    obtain ⟨k,hk⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdK
    have heq : k^2+3*h^2=4 := by
      apply mul_left_cancel₀ (a:=(p:ℤ)^2) (pow_ne_zero _ hpn)
      rw [hh,hk] at hid
      linear_combination hid
    have hD : 2*D=b*k+(2*a-b)*h := by
      apply mul_left_cancel₀ (a:=(p:ℤ)) hpn
      dsimp [K] at hk
      linear_combination b*hk+(2*a-b)*hh-2*D*hpab
    have hk' : -2 ≤ k ∧ k ≤ 2 := by
      constructor <;> by_contra! ht <;>
        nlinarith only [heq, sq_nonneg h, sq_nonneg (k+2), sq_nonneg (k-2), ht]
    have hh' : -1 ≤ h ∧ h ≤ 1 := by
      constructor <;> by_contra! ht <;>
        nlinarith only [heq, sq_nonneg k, sq_nonneg (h+1), sq_nonneg (h-1), ht]
    obtain ⟨_,_⟩ := hk'
    obtain ⟨_,_⟩ := hh'
    interval_cases h <;> interval_cases k <;> norm_num at heq
    all_goals ring_nf at hD
    all_goals omega
  have hprod : (p:ℤ) ∣ (A*D-B*C)*(A*D+B*C-B*D) := ⟨D^2-B^2,by
    linear_combination D^2*h₁-B^2*h₂⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hprod with h|h
  · exact oriented A B h₁ h
  · have hd : (p:ℤ) ∣ (B-A)*D-B*C := by
      simpa only [show (B-A)*D-B*C = -(A*D+B*C-B*D) by ring, dvd_neg] using h
    have h' := oriented (B-A) B (by linear_combination h₁) hd
    omega

private theorem cube_factor_second_mod_eighteen {x : ℕ} {δ w : Eisen}
    (hα : (⟨(x:ℤ),1⟩ : Eisen) = w^3*δ) : δ.im%18=1 ∨ δ.im%18=17 := by
  have hi := congrArg QuadraticAlgebra.im hα
  simp only [pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hi
  exact thue_coordinate_mod_eighteen (A:=δ.re) (B:=δ.im) (s:=w.re) (t:=w.im)
    (by linear_combination -hi)

/-- If an oriented cofactor has trace ±1, the vector 1-ω represents
±3. This divisor cannot be a signed cube. -/
private theorem no_trace_one_orientation (table : HoshiParameterList)
    {x : ℕ} (hx : 2 ≤ x) (hxs : x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 19 ∧ x ≠ 23)
    {δ w : Eisen} (hα : (⟨(x:ℤ),1⟩ : Eisen) = δ*w^3)
    (htr : 2*δ.re-δ.im=1 ∨ 2*δ.re-δ.im= -1) : False := by
  let g : Eisen := ⟨1,-1⟩
  have hL : (δ*g^3).im= -3*(2*δ.re-δ.im) := by
    simp only [g,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    ring
  have hsign : (δ*g^3).im=3 ∨ (δ*g^3).im= -3 := by omega
  have hdiv : (δ*g^3).im ∣ 9*δ.norm := by
    rcases hsign with h|h
    · exact ⟨3*δ.norm,by rw [h]; ring⟩
    · exact ⟨-3*δ.norm,by rw [h]; ring⟩
  obtain ⟨_,k,hk⟩ := oriented_divisor_determines_point table hx hxs hα g hdiv
  rw [hk] at hsign
  have h3 : (3:ℤ) ∣ k^3 := hsign.elim (fun h => h ▸ (dvd_refl _))
    (fun h => h ▸ (by decide : (3:ℤ) ∣ -3))
  obtain ⟨j,rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3
  rcases hsign with h|h <;> ring_nf at h <;> omega

private theorem abscissa_of_large_prime_divisor {x p : ℕ} (hp : p.Prime) (hp13 : 13<p)
    (hdiv : p ∣ x^2-x+1) : 2≤x ∧ x≠2 ∧ x≠5 ∧ x≠19 ∧ x≠23 := by
  have hsmall : ¬ (x=0 ∨ x=1 ∨ x=2 ∨ x=5 ∨ x=19 ∨ x=23) := by
    intro h
    have hd : p ∣ (3*7*13)^3 := hdiv.trans (by rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hd) with h|h
    · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  omega

/-- Uniform exclusion for prime cofactors p=(3b²+1)/4 with b≡±17
modulo 36. Both possible oriented norm representations have trace ±1. -/
theorem no_quadratic_cofactor_trace_one_prime (table : HoshiParameterList)
    {p b : ℕ} (hp : p.Prime) (hres : b%36=17 ∨ b%36=19)
    (hval : 4*p=3*b^2+1) (x v : ℕ) : x^2-x+1 ≠ p*v^3 := by
  intro hq
  have hb : 17 ≤ b := by omega
  have hp13 : 13 < p := by
    have := Nat.pow_le_pow_left hb 2
    omega
  have hdiv : p ∣ x^2-x+1 := ⟨v^3,hq⟩
  obtain ⟨hx,hxs⟩ := abscissa_of_large_prime_divisor hp hp13 hdiv
  let a : ℤ := ((b:ℤ)+1)/2
  have hres' : (b:ℤ)%36=17 ∨ (b:ℤ)%36=19 := by exact_mod_cast hres
  have ha : 2*a-(b:ℤ)=1 := by dsimp [a]; omega
  have hval' : 4*(p:ℤ)=3*(b:ℤ)^2+1 := by exact_mod_cast hval
  have hN : a^2-a*b+(b:ℤ)^2 = (p:ℤ) := by
    have h : (2*a-(b:ℤ))^2=1 := by rw [ha]; decide
    apply mul_left_cancel₀ (a:=(4:ℤ)) (by decide)
    linear_combination h-hval'
  obtain ⟨δ,w,hn,_,hα,hpos⟩ := eisenstein_cube_factorization hq
  have hδ := (norm_coords δ).symm.trans hn
  have h18 := cube_factor_second_mod_eighteen hα
  have hposs := second_coordinates_at_prime_norm hp hN hδ
  have hB : δ.im=(b:ℤ) := by omega
  rw [hB] at hδ
  have ht : (2*δ.re-(b:ℤ)-1)*(2*δ.re-b+1)=0 := by linear_combination 4*hδ+hval'
  apply no_trace_one_orientation table (x:=x) hx hxs
    (by simpa only [mul_comm δ (w^3)] using hα : (⟨(x:ℤ),1⟩ : Eisen)=δ*w^3)
  rcases mul_eq_zero.mp ht with h|h <;> omega

/-- Complete external check for the two cubics at 919:
`thue(thueinit(17*x^3+54*x^2-105*x+17,1),1)` and
`thue(thueinit(35*x^3-51*x^2-54*x+35,1),1)` both returned the empty list.
Lean proves that these two cubics exhaust all possible integer points. -/
theorem thue919_of_quadratic_cofactor {x v : ℕ} (hq : x^2-x+1=919*v^3) :
    ∃ s t : ℤ, 17*s^3+54*s^2*t-105*s*t^2+17*t^3=1 ∨
      35*s^3-51*s^2*t-54*s*t^2+35*t^3=1 := by
  obtain ⟨A,B,s,t,hpos,hN,_,_,hi⟩ := quadratic_cofactor_iff_thue.mp hq
  have hposs := second_coordinates_at_prime_norm (p:=919) (by norm_num)
    (A:=18) (B:=35) (by decide) hN
  have h18 := thue_coordinate_mod_eighteen hi
  obtain rfl|rfl : B=17 ∨ B=35 := by omega
  · have hA : (A-35)*(A+18)=0 := by linear_combination hN
    rcases mul_eq_zero.mp hA with h|h
    · obtain rfl : A=35 := by omega
      exact ⟨s,t,Or.inl (by linear_combination hi)⟩
    · obtain rfl : A= -18 := by omega
      exact ⟨t,s,Or.inl (by linear_combination hi)⟩
  · have hA : (A-18)*(A-17)=0 := by linear_combination hN
    rcases mul_eq_zero.mp hA with h|h
    · obtain rfl : A=18 := by omega
      exact ⟨s,t,Or.inr (by linear_combination hi)⟩
    · obtain rfl : A=17 := by omega
      exact ⟨t,s,Or.inr (by linear_combination hi)⟩

private theorem primary_second_coordinate_unique {p : ℕ} (hp : p.Prime)
    (hp9 : (p:ZMod 9)=4 ∨ (p:ZMod 9)=7) {A B C D : ℤ}
    (hN : A^2-A*B+B^2=(p:ℤ)) (hN' : C^2-C*D+D^2=(p:ℤ))
    (hB : 0≤B) (hD : 0≤D) (hb : B%18=1 ∨ B%18=17) (hd : D%18=1 ∨ D%18=17) : D=B := by
  have mod9 (z : ℤ) (h : z%18=1 ∨ z%18=17) : (z:ZMod 9)=1 ∨ (z:ZMod 9)=8 := by
    have hh : z%9=1 ∨ z%9=8 := by omega
    rw [← ZMod.intCast_mod z 9]
    rcases hh with h|h <;> rw [show ((9:ℕ):ℤ)=9 by decide,h] <;> decide
  have hcast := congrArg (fun z : ℤ => (z:ZMod 9)) hN
  push_cast at hcast
  have check : ∀ a b d : ZMod 9, (a^2-a*b+b^2=4 ∨ a^2-a*b+b^2=7) →
      (b=1 ∨ b=8) → (d=1 ∨ d=8) → (d^2-a^2)*(d^2-(a-b)^2) ≠ 0 := by decide
  have hne := check A B D (hp9.imp (hcast.trans ·) (hcast.trans ·)) (mod9 _ hb) (mod9 _ hd)
  rcases second_coordinates_at_prime_norm hp hN hN' with h|h|h
  · exact h
  · omega
  · exfalso
    have hz : (D^2-A^2)*(D^2-(A-B)^2)=0 := by
      rcases h with h|h|h|h <;> rw [h] <;> ring
    have hmod := congrArg (fun z : ℤ => (z:ZMod 9)) hz
    exact hne (by simpa only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_zero] using hmod)

private theorem equal_second_coordinate_implies_equal_abscissa (table : HoshiParameterList)
    {x x' : ℕ} {δ w ε z : Eisen} (hx : 2≤x)
    (hxs : x≠2 ∧ x≠5 ∧ x≠19 ∧ x≠23)
    (hα : (⟨(x:ℤ),1⟩ : Eisen) = w^3*δ) (hα' : (⟨(x':ℤ),1⟩ : Eisen) = z^3*ε)
    (hn : δ.norm=ε.norm) (hB : ε.im=δ.im) : x=x' := by
  have hN := (norm_coords δ).symm.trans (hn.trans (norm_coords ε))
  rw [hB] at hN
  have hA : (ε.re-δ.re)*(ε.re-(δ.im-δ.re))=0 := by linear_combination -hN
  obtain ⟨g,r,hg,hr⟩ : ∃ g : Eisen, ∃ r : ℤ, δ*g^3=⟨r,1⟩ ∧ (r=x' ∨ r=1-x') := by
    rcases mul_eq_zero.mp hA with h|h
    · have hz : δ=ε := by ext <;> omega
      exact ⟨z,x',by simpa only [hz,mul_comm ε (z^3)] using hα'.symm,Or.inl rfl⟩
    · have hc : δ= -star ε := by
        ext <;> simp only [QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,
          QuadraticAlgebra.re_star,QuadraticAlgebra.im_star] <;> omega
      refine ⟨star z,1-(x':ℤ),?_,Or.inr rfl⟩
      calc
        δ*(star z)^3 = -star (z^3*ε) := by rw [hc,star_mul,star_pow]; ring
        _ = _ := by
          rw [← hα']
          ext <;> simp
          ring
  have hL : (δ*g^3).im ∣ 9*δ.norm := by rw [hg]; exact one_dvd _
  have h := (oriented_divisor_determines_point table hx hxs
    (by simpa only [mul_comm δ (w^3)] using hα : (⟨(x:ℤ),1⟩ : Eisen) = δ*w^3) g hL).1
  rw [hg] at h
  change r=(x:ℤ)*1 at h
  omega

/-- For a prime cofactor 4 or 7 modulo nine, there is at most one
positive abscissa x ≥ 2. This includes arbitrarily large cube divisors. -/
theorem prime_cofactor_unique_abscissa (table : HoshiParameterList) {p x x' v v' : ℕ}
    (hp : p.Prime) (hp9 : p%9=4 ∨ p%9=7) (hx : 2≤x) (_hx' : 2≤x')
    (hq : x^2-x+1=p*v^3) (hq' : x'^2-x'+1=p*v'^3) : x=x' := by
  have hp' : (p:ZMod 9)=4 ∨ (p:ZMod 9)=7 := by
    rw [← ZMod.natCast_mod p 9]
    rcases hp9 with h|h <;> rw [h] <;> decide
  have hxs : x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 19 ∧ x ≠ 23 := by
    have check : ∀ m k : ZMod 9, (m=4 ∨ m=7) → m*k^3≠3 ∧ m*k^3≠1 := by decide
    have bad := check p v hp'
    have he : ((x^2-x+1:ℕ):ZMod 9)=(p:ZMod 9)*v^3 := by rw [hq]; push_cast; rfl
    have exclude (t : ℕ) (ht : x=t)
        (hv : ((t^2-t+1:ℕ):ZMod 9)=3 ∨ ((t^2-t+1:ℕ):ZMod 9)=1) : False := by
      subst t
      exact hv.elim (fun h => bad.1 (he.symm.trans h)) (fun h => bad.2 (he.symm.trans h))
    exact ⟨fun h => exclude 2 h (by decide), fun h => exclude 5 h (by decide),
      fun h => exclude 19 h (by decide), fun h => exclude 23 h (by decide)⟩
  obtain ⟨δ,w,hM,_,hα,hpos⟩ := eisenstein_cube_factorization hq
  obtain ⟨ε,z,hM',_,hα',hpos'⟩ := eisenstein_cube_factorization hq'
  have hN := (norm_coords δ).symm.trans hM
  have hN' := (norm_coords ε).symm.trans hM'
  have hB := primary_second_coordinate_unique hp hp' hN hN' hpos hpos'
    (cube_factor_second_mod_eighteen hα) (cube_factor_second_mod_eighteen hα')
  exact equal_second_coordinate_implies_equal_abscissa table hx hxs hα hα' (hM.trans hM'.symm) hB

/-- For these primes, a single integral point determines the complete
list with x ≥ 2, including the cube base. -/
theorem prime_cofactor_integer_points_iff (table : HoshiParameterList) {p a w x v : ℕ}
    (hp : p.Prime) (hp9 : p%9=4 ∨ p%9=7) (ha : 2≤a) (hx : 2≤x)
    (hknown : a^2-a+1=p*w^3) : x^2-x+1=p*v^3 ↔ x=a ∧ v=w := by
  constructor
  · intro hq
    obtain rfl : x=a := prime_cofactor_unique_abscissa table hp hp9 hx ha hq hknown
    exact ⟨rfl, (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
      (Nat.eq_of_mul_eq_mul_left hp.pos (hq.symm.trans hknown))⟩
  · rintro ⟨rfl,rfl⟩
    exact hknown

/-- The point (343h+19,7) rules out every prime of the indicated form
and residue class as a cofactor in the exact website reduction. -/
theorem no_seven_point_prime_cofactor (table : HoshiParameterList) {p h x u v : ℕ}
    (hp : p.Prime) (hp9 : p%9=4 ∨ p%9=7) (hP : p=343*h^2+37*h+1)
    (hx : 2≤x) (hq : x^2-x+1=p*v^3) (hu : u^3 ∣ (x+1)*Nat.gcd 3 p) : ¬ p<u^3 := by
  have hh : 2≤h := by
    by_contra! hl
    interval_cases h <;> norm_num at hP <;> subst p <;> norm_num at hp
  let a := 343*h+19
  have ha : 2≤a := by dsimp [a]; omega
  have hknown : a^2-a+1=p*7^3 := by
    have H := Nat.sub_add_cancel (Nat.le_self_pow (by decide : 2≠0) a)
    rw [hP]
    dsimp [a] at H ⊢
    nlinarith only [H]
  obtain ⟨hxa,_⟩ := (prime_cofactor_integer_points_iff table hp hp9 ha hx hknown).mp hq
  have hpbig : a+1≤p := by
    have hm := Nat.mul_le_mul_right h hh
    dsimp [a]
    nlinarith only [hm,hP,hh]
  have hp3 : ¬p∣3 := by
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    dsimp [a] at hpbig
    omega
  rw [(hp.coprime_iff_not_dvd.mpr hp3).symm.gcd_eq_one, mul_one, hxa] at hu
  exact not_lt_of_ge ((Nat.le_of_dvd (by omega) hu).trans hpbig)

/-- For every prime p > 3, its positive integral points with x ≥ 2
occupy at most two abscissas. For p=307 both values occur. -/
theorem prime_cofactor_at_most_two (table : HoshiParameterList) {p x₁ x₂ x₃ v₁ v₂ v₃ : ℕ}
    (hp : p.Prime) (hp3 : 3<p) (h₁ : 2≤x₁) (h₂ : 2≤x₂) (_h₃ : 2≤x₃)
    (hq₁ : x₁^2-x₁+1=p*v₁^3) (hq₂ : x₂^2-x₂+1=p*v₂^3) (hq₃ : x₃^2-x₃+1=p*v₃^3) :
    x₁=x₂ ∨ x₁=x₃ ∨ x₂=x₃ := by
  by_cases hs : p≤13
  · have hr := quadratic_prime_mod_three hp (by omega) (show p ∣ x₁^2-x₁+1 from ⟨v₁^3,hq₁⟩)
    have h10 : p≠10 := by rintro rfl; norm_num at hp
    have hp9 : p%9=4 ∨ p%9=7 := by omega
    exact Or.inl (prime_cofactor_unique_abscissa table hp hp9 h₁ h₂ hq₁ hq₂)
  have hxs₁ := (abscissa_of_large_prime_divisor hp (by omega) ⟨v₁^3,hq₁⟩).2
  have hxs₂ := (abscissa_of_large_prime_divisor hp (by omega) ⟨v₂^3,hq₂⟩).2
  obtain ⟨δ,w,hM,_,hα,hpos⟩ := eisenstein_cube_factorization hq₁
  obtain ⟨ε,z,hM',_,hα',hpos'⟩ := eisenstein_cube_factorization hq₂
  obtain ⟨θ,t,hM'',_,hα'',hpos''⟩ := eisenstein_cube_factorization hq₃
  have hN := (norm_coords δ).symm.trans hM
  have hcoord₂ := second_coordinates_at_prime_norm hp hN ((norm_coords ε).symm.trans hM')
  have hcoord₃ := second_coordinates_at_prime_norm hp hN ((norm_coords θ).symm.trans hM'')
  have odd_im {x : ℕ} {a b : Eisen} (h : (⟨(x:ℤ),1⟩ : Eisen) = b^3*a) : a.im%2=1 := by
    have := cube_factor_second_mod_eighteen h
    omega
  have hpair : ε.im=δ.im ∨ θ.im=δ.im ∨ θ.im=ε.im := by
    have hB := odd_im hα
    have hD := odd_im hα'
    have hE := odd_im hα''
    rcases hcoord₂ with h|h|h|h|h|h <;> rcases hcoord₃ with j|j|j|j|j|j <;> omega
  rcases hpair with h|h|h
  · exact Or.inl (equal_second_coordinate_implies_equal_abscissa table h₁ hxs₁ hα hα' (hM.trans hM'.symm) h)
  · exact Or.inr (Or.inl (equal_second_coordinate_implies_equal_abscissa table h₁ hxs₁ hα hα'' (hM.trans hM''.symm) h))
  · exact Or.inr (Or.inr (equal_second_coordinate_implies_equal_abscissa table h₂ hxs₂ hα' hα'' (hM'.trans hM''.symm) h))

/-- Two different known abscissas exhaust the integral points at any such prime. -/
theorem prime_cofactor_two_known_points_iff (table : HoshiParameterList) {p a b w z x v : ℕ}
    (hp : p.Prime) (hp3 : 3<p) (ha : 2≤a) (hb : 2≤b) (hx : 2≤x) (hne : a≠b)
    (hq₁ : a^2-a+1=p*w^3) (hq₂ : b^2-b+1=p*z^3) :
    x^2-x+1=p*v^3 ↔ (x=a ∧ v=w) ∨ (x=b ∧ v=z) := by
  constructor
  · intro hq
    rcases prime_cofactor_at_most_two table hp hp3 hx ha hb hq hq₁ hq₂ with h|h|h
    · subst x
      exact Or.inl ⟨rfl, (Nat.pow_left_inj (by decide : 3≠0)).mp
        (Nat.eq_of_mul_eq_mul_left hp.pos (hq.symm.trans hq₁))⟩
    · subst x
      exact Or.inr ⟨rfl, (Nat.pow_left_inj (by decide : 3≠0)).mp
        (Nat.eq_of_mul_eq_mul_left hp.pos (hq.symm.trans hq₂))⟩
    · exact (hne h).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hq₁
    · exact hq₂

theorem quadratic_cofactor_307_iff (table : HoshiParameterList) {x v : ℕ} (hx : 2≤x) :
    x^2-x+1=307*v^3 ↔ (x=18 ∧ v=1) ∨ (x=325 ∧ v=7) :=
  prime_cofactor_two_known_points_iff table (by norm_num) (by decide) (by decide) (by decide) hx
    (by decide) (by decide) (by decide)

/-- Keep the website target verbatim. A witness cannot use 307; at every
prime cofactor with a unique point, even a single known point must already
satisfy the necessary bounds on its abscissa and cube base. -/
theorem target_iff_restricted_prime_points (table : HoshiParameterList) :
    (type_of% @OMA.S_mo_415350.main) ↔
    ∃ x m u v : ℕ, 2≤x ∧ 1<v ∧ x^2-x+1=m*v^3 ∧ u^3 ∣ (x+1)*Nat.gcd 3 m ∧ m<u^3 ∧
      m≠307 ∧ (m.Prime → (m%9=4 ∨ m%9=7) →
        ∀ a w : ℕ, 2≤a → a^2-a+1=m*w^3 → m≤a ∧ 1<w) := by
  rw [target_iff_quadratic_cofactor]
  constructor
  · rintro ⟨x,m,u,v,hx,hv,hq,hu,hsmall⟩
    refine ⟨x,m,u,v,hx,hv,hq,hu,hsmall,?_,?_⟩
    · rintro rfl
      rcases (quadratic_cofactor_307_iff table hx).mp hq with h|h
      · omega
      · obtain ⟨rfl,_⟩ := h
        have hbound : u^3≤326 := Nat.le_of_dvd (by decide)
          (show u^3 ∣ 326 by simpa only [show (325+1)*Nat.gcd 3 307=326 by decide] using hu)
        by_cases hs : u≤6
        · have := Nat.pow_le_pow_left hs 3
          omega
        · have := Nat.pow_le_pow_left (show 7≤u by omega) 3
          omega
    · intro hp hp9 a w ha hw
      obtain ⟨rfl,rfl⟩ := (prime_cofactor_integer_points_iff table hp hp9 ha hx hw).mp hq
      have hnp : ¬m∣3 := by
        intro h
        have := Nat.le_of_dvd (by decide) h
        omega
      rw [(hp.coprime_iff_not_dvd.mpr hnp).symm.gcd_eq_one,mul_one] at hu
      have hb := Nat.le_of_dvd (Nat.succ_pos _) hu
      exact ⟨by omega,hv⟩
  · rintro ⟨x,m,u,v,hx,hv,hq,hu,hsmall,_⟩
    exact ⟨x,m,u,v,hx,hv,hq,hu,hsmall⟩

/-- Coordinates of (A+B*r)^n in the order Z[r], where r³=D. -/
def binomialPowerCoefficients (D A B : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | n+1 =>
    let z := binomialPowerCoefficients D A B n
    (A*z.1+D*B*z.2.2, B*z.1+A*z.2.1, B*z.2.1+A*z.2.2)

private theorem binomialPowerCoefficients_eval {D A B : ℤ} {r : ℝ} (hr : r^3=(D:ℝ))
    (n : ℕ) :
    let z := binomialPowerCoefficients D A B n
    (z.1:ℝ)+z.2.1*r+z.2.2*r^2=((A:ℝ)+B*r)^n := by
  induction n with
  | zero => norm_num [binomialPowerCoefficients]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pow_succ ((A:ℝ)+B*r) n,← ih]
    simp only [binomialPowerCoefficients,Int.cast_add,Int.cast_mul]
    rw [← hr]
    ring

/-- Delaunay's theorem for the order Z[r]. A solution of A³+D B³=1
whose binomial unit is in (0,1) generates the positive units. A positive
unit below one is therefore a positive power of that binomial. The norm
and the coefficients here are in the basis (1,r,r²).
W. Ljunggren, Math. Scand. 1 (1953), 297, Sect. 1.
https://doi.org/10.7146/math.scand.a-10388 -/
def DelaunayOrderUnitTheorem : Prop :=
  ∀ (D : ℕ) (r : ℝ), 0<D → (∀ j : ℕ, D≠j^3) → 0<r → r^3=(D:ℝ) →
    ∀ A B : ℤ, B≠0 → A^3+(D:ℤ)*B^3=1 →
      0<(A:ℝ)+B*r → (A:ℝ)+B*r<1 →
      ∀ i j l : ℤ, i^3+(D:ℤ)*j^3+(D:ℤ)^2*l^3-3*D*i*j*l=1 →
        0<(i:ℝ)+j*r+l*r^2 → (i:ℝ)+j*r+l*r^2<1 →
        ∃ n : ℕ, 0<n ∧ binomialPowerCoefficients (D:ℤ) A B n=(i,j,l)

/-- The unit of any positive solution is smaller than 1/(3x²). -/
private theorem direct_binomial_unit_size {x z : ℝ} (hx : 0<x) (hz : 0<z)
    (he : z^3=x^3+1) : 0<z-x ∧ z-x<1 ∧ 3*x^2*(z-x)<1 := by
  have hzx : x<z := by
    by_contra! h
    have := pow_le_pow_left₀ hz.le h 3
    linarith
  have hnext : z<x+1 := by
    by_contra! h
    have := pow_le_pow_left₀ (by positivity : 0≤x+1) h 3
    nlinarith only [this,he,sq_nonneg x,hx]
  have h : 0<(z-x)^2*(z+2*x) := by positivity
  refine ⟨by linarith only [hzx],by linarith only [hnext],?_⟩
  nlinarith only [he,h]

/-- A unit with constant coefficient one must be at least the third
power of a solution's binomial unit. Its first two powers have constant
coefficients -x and x², respectively. -/
private theorem constant_one_unit_bound (del : DelaunayOrderUnitTheorem) {D x y : ℕ}
    (hx : 2≤x) (hy : 0<y) (he : x^3+1=D*y^3) {r : ℝ} (hr : 0<r) (hr3 : r^3=(D:ℝ))
    {j l : ℤ} (hnorm : (1:ℤ)^3+(D:ℤ)*j^3+(D:ℤ)^2*l^3-3*D*1*j*l=1)
    (ht0 : 0<(1:ℝ)+j*r+l*r^2) (ht1 : (1:ℝ)+j*r+l*r^2<1) :
    3*(3*(x:ℝ)^3)^2*((1:ℝ)+j*r+l*r^2)<1 ∧
      ∃ n : ℕ, 0<n ∧ binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) n=(1,j,l) := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hn (v : ℕ) : D≠v^3 := by
    rintro rfl
    have hv : v≠0 := by rintro rfl; simp at hd
    exact fermatLastTheoremThree x 1 (v*y) (by omega) one_ne_zero (Nat.mul_ne_zero hv hy.ne')
      (by simpa [mul_pow] using he)
  have heR : (x:ℝ)^3+1=(D:ℝ)*(y:ℝ)^3 := by exact_mod_cast he
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hz : ((y:ℝ)*r)^3=(x:ℝ)^3+1 := by rw [mul_pow,hr3,heR,mul_comm]
  have hxR : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  obtain ⟨hpos,hlt,hbound⟩ := direct_binomial_unit_size hxR (by positivity) hz
  have hnum : (-(x:ℤ))^3+(D:ℤ)*(y:ℤ)^3=1 := by linear_combination -heZ
  have h := del D r hd hn hr hr3 (-(x:ℤ)) (y:ℤ) (by exact_mod_cast hy.ne') hnum
  push_cast at h
  obtain ⟨n,hn0,hnp⟩ := h (by linarith only [hpos]) (by linarith only [hlt]) 1 j l hnorm (by simpa using ht0) (by simpa using ht1)
  have hn3 : 3≤n := by
    by_contra! hl
    have c := congrArg Prod.fst hnp
    rcases (show n=1 ∨ n=2 by omega) with rfl|rfl <;> norm_num [binomialPowerCoefficients] at c
    · omega
    · nlinarith only [c,show (2:ℤ)≤x by exact_mod_cast hx,sq_nonneg ((x:ℤ)-2)]
  have heval := binomialPowerCoefficients_eval (D:=(D:ℤ)) (A:= -(x:ℤ)) (B:=(y:ℤ))
    (by simpa using hr3) n
  dsimp only at heval
  rw [hnp] at heval
  push_cast at heval
  have hpow : (1:ℝ)+j*r+l*r^2 ≤ ((y:ℝ)*r-x)^3 := by
    rw [heval,show -(x:ℝ)+y*r=(y:ℝ)*r-x by ring]
    exact pow_le_pow_of_le_one hpos.le hlt.le hn3
  have hcube := pow_lt_pow_left₀ hbound (by positivity : 0≤3*(x:ℝ)^2*((y:ℝ)*r-x)) (by decide : 3≠0)
  refine ⟨?_,n,hn0,hnp⟩
  nlinarith only [hcube,mul_le_mul_of_nonneg_left hpow (show 0≤27*(x:ℝ)^6 by positivity)]


private theorem rational_cube_unit_size {a w t : ℝ} (ha : 0<a) (hw : 0<w)
    (hne : w≠a) (he : (w-a)^3=(w^3-a^3)*t) :
    0<t ∧ t<1 ∧ ∀ x : ℝ, 3*x^2*t<1 → x*|w^3-a^3|<3*max (w^3) (a^3) := by
  let S := w^2+w*a+a^2
  have hS : 0<S := by dsimp [S]; positivity
  have hf : w^3-a^3=(w-a)*S := by dsimp [S]; ring
  have htS : t*S=(w-a)^2 := by
    apply mul_left_cancel₀ (a:=w-a) (sub_ne_zero.mpr hne)
    rw [hf] at he
    linear_combination -he
  have ht0 : 0<t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hS.le
    rw [htS] at this
    exact (not_lt_of_ge this) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have ht1 : t<1 := by
    by_contra! h
    have hle := mul_le_mul_of_nonneg_right h hS.le
    rw [htS,one_mul] at hle
    dsimp [S] at hle
    nlinarith only [hle,mul_pos hw ha]
  refine ⟨ht0,ht1,?_⟩
  intro x hx
  let M := max w a
  have hwM : w≤M := le_max_left _ _
  have haM : a≤M := le_max_right _ _
  have hM : 0≤M := hw.le.trans hwM
  have hSM : S≤3*M^2 := by
    dsimp [S]
    nlinarith only [pow_le_pow_left₀ hw.le hwM 2,pow_le_pow_left₀ ha.le haM 2,
      mul_le_mul hwM haM ha.le hM]
  have hB : (w^3-a^3)^2=t*S^3 := by rw [hf,mul_pow,← htS]; ring
  have hS3 := pow_le_pow_left₀ hS.le hSM 3
  have hsmall := mul_lt_mul_of_pos_right hx (pow_pos hS 3)
  have hs : (x*|w^3-a^3|)^2<(3*M^3)^2 := by
    rw [mul_pow,sq_abs,hB]
    nlinarith only [hS3,hsmall]
  have hm : max (w^3) (a^3)=M^3 := by
    rcases le_total w a with h|h
    · simp only [M,max_eq_right h,max_eq_right (pow_le_pow_left₀ hw.le h 3)]
    · simp only [M,max_eq_left h,max_eq_left (pow_le_pow_left₀ ha.le h 3)]
  rw [hm]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hs

private theorem rational_cube_gap_and_power (del : DelaunayOrderUnitTheorem) {D x y a c : ℕ}
    (hx : 2≤x) (hy : 0<y) (he : x^3+1=D*y^3) (ha : 0<a) (hc : 0<c)
    {k : ℤ} (hk : 3*(a:ℤ)*c=((D:ℤ)*c^3-a^3)*k) :
    (x:ℤ)^3*|(D:ℤ)*c^3-a^3| < max ((D:ℤ)*c^3) ((a:ℤ)^3) ∧
      ∃ n : ℕ, 0<n ∧ binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) n=(1,k*a,-k*c) := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  let r := (D:ℝ)^((3:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have hr3 : r^3=(D:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hN : (1:ℤ)^3+(D:ℤ)*(k*a)^3+(D:ℤ)^2*(-k*c)^3-3*D*1*(k*a)*(-k*c)=1 := by
    linear_combination (D:ℤ)*k^2*hk
  have hkR : 3*(a:ℝ)*c=((D:ℝ)*c^3-(a:ℝ)^3)*(k:ℝ) := by exact_mod_cast hk
  have hw : ((c:ℝ)*r)^3=(D:ℝ)*c^3 := by rw [mul_pow,hr3,mul_comm]
  have hne : (c:ℝ)*r≠a := by
    intro h
    rw [h] at hw
    rw [← hw,sub_self,zero_mul] at hkR
    linarith only [hkR,show 0<3*(a:ℝ)*c by positivity]
  let t := (1:ℝ)+(k:ℝ)*a*r-(k:ℝ)*c*r^2
  have huE : ((c:ℝ)*r-a)^3=(((c:ℝ)*r)^3-(a:ℝ)^3)*t := by
    rw [hw]
    dsimp [t]
    linear_combination (c:ℝ)^3*hr3-((c:ℝ)*r^2-(a:ℝ)*r)*hkR
  obtain ⟨h0,h1,hbound⟩ := rational_cube_unit_size (by exact_mod_cast ha) (by positivity) hne huE
  have ht : (1:ℝ)+((k*(a:ℤ):ℤ):ℝ)*r+((-k*(c:ℤ):ℤ):ℝ)*r^2=t := by dsimp [t]; push_cast; ring
  obtain ⟨hstrong,hpower⟩ := constant_one_unit_bound del hx hy he hr hr3 hN (ht ▸ h0) (ht ▸ h1)
  rw [ht] at hstrong
  have H := hbound (3*(x:ℝ)^3) hstrong
  rw [hw] at H
  have H' : (x:ℝ)^3*|(D:ℝ)*c^3-(a:ℝ)^3| < max ((D:ℝ)*c^3) ((a:ℝ)^3) := by linarith only [H]
  exact ⟨by exact_mod_cast H',hpower⟩

/-- A rational cubic remainder that divides 3ac gives a sharp gap for
any positive integral solution of x³+1=D y³. For a=x,c=y the two sides
are consecutive integers. -/
theorem multiplier_rational_cube_gap (del : DelaunayOrderUnitTheorem) {D x y a c : ℕ}
    (hx : 2≤x) (hy : 0<y) (he : x^3+1=D*y^3) (ha : 0<a) (hc : 0<c)
    (hdvd : ((D:ℤ)*c^3-a^3) ∣ 3*(a:ℤ)*c) :
    (x:ℤ)^3*|(D:ℤ)*c^3-a^3| < max ((D:ℤ)*c^3) ((a:ℤ)^3) := by
  obtain ⟨k,hk⟩ := hdvd
  exact (rational_cube_gap_and_power del hx hy he ha hc hk).1

/-- No different rational with denominator at most y can satisfy the
order-unit divisibility condition. Thus a single such rational with
denominator c is enough to bound all positive solutions by y ≤ c. -/
theorem solution_has_least_cube_denominator (del : DelaunayOrderUnitTheorem) {D x y a c : ℕ}
    (hx : 2≤x) (hy : 0<y) (he : x^3+1=D*y^3) (ha : 0<a) (hc : 0<c)
    (hdvd : ((D:ℤ)*c^3-a^3) ∣ 3*(a:ℤ)*c) (hcy : c≤y) : a=x ∧ c=y := by
  have hg := multiplier_rational_cube_gap del hx hy he ha hc hdvd
  let T := (x:ℤ)^3
  let V := (D:ℤ)*c^3
  let Z := (a:ℤ)^3
  let b := |V-Z|
  change T*b < max V Z at hg
  have hT : 8≤T := by
    dsimp only [T]
    exact_mod_cast (show 8≤x^3 from Nat.pow_le_pow_left hx 3)
  have hV : V≤T+1 := by
    dsimp [V,T]
    exact_mod_cast ((Nat.mul_le_mul_left D (Nat.pow_le_pow_left hcy 3)).trans_eq he.symm)
  have hdiff : V-Z≤b ∧ Z-V≤b := ⟨le_abs_self _,by simpa only [b, abs_sub_comm V Z] using le_abs_self (Z-V)⟩
  have hMax : max V Z≤T+1+b := by
    have hb : 0≤b := abs_nonneg _
    omega
  have hb1 : b≤1 := by
    by_contra! h
    have := mul_nonneg (by omega : 0≤T-1) (by omega : 0≤b-2)
    nlinarith only [this,hg,hMax,hT]
  have hne : V≠Z := by
    intro hh
    change (V-Z) ∣ 3*(a:ℤ)*c at hdvd
    rw [hh,sub_self,zero_dvd_iff] at hdvd
    have : 0<3*(a:ℤ)*c := by positivity
    omega
  have hb : b=1 := by dsimp [b] at hb1 ⊢; omega
  rw [hb,mul_one] at hg
  have hZ : Z≤T := by
    by_contra! h
    have hxa : x<a := by
      by_contra! hle
      have h' : Z≤T := by dsimp only [Z,T]; exact_mod_cast (Nat.pow_le_pow_left hle 3)
      omega
    have hz : ((x:ℤ)+1)^3≤Z := by dsimp only [Z]; exact_mod_cast (Nat.pow_le_pow_left (show x+1≤a by omega) 3)
    have hZ' : Z≤T+2 := by omega
    dsimp only [T] at hZ'
    nlinarith only [hz,hZ',sq_nonneg (x:ℤ),show 2≤(x:ℤ) by exact_mod_cast hx]
  have hVT : V=T+1 := by omega
  have hZT : Z=T := by omega
  dsimp only [Z,T] at hZT
  dsimp only [V,T] at hVT
  have heq : D*c^3=D*y^3 := by rw [← he]; exact_mod_cast hVT
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  exact ⟨(Nat.pow_left_inj (by decide : 3≠0)).mp (by exact_mod_cast hZT),(Nat.pow_left_inj (by decide : 3≠0)).mp (Nat.eq_of_mul_eq_mul_left hd heq)⟩

/-- A small denominator certificate excludes D as an actual website
multiplier. This applies to either sign of D c³-a³. -/
theorem no_multiplier_of_small_cube_denominator (del : DelaunayOrderUnitTheorem)
    {D x y a c : ℕ} (hDx : D<x) (hy : 0<y) (he : x^3+1=D*y^3)
    (ha : 0<a) (hc : 0<c) (hcube : c^3≤D^2) : ¬ ((D:ℤ)*c^3-a^3) ∣ 3*(a:ℤ)*c := by
  intro hdvd
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hbig : x^2<y^3 := by
    by_contra! hle
    have h := Nat.mul_le_mul hDx.le hle
    nlinarith only [h,he]
  have hc3 := (hcube.trans (Nat.pow_le_pow_left hDx.le 2)).trans_lt hbig
  have hcy : c<y := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 3)) hc3
  exact hcy.ne (solution_has_least_cube_denominator del (by omega) hy he ha hc hdvd hcy.le).2

/-- The exact website target with the small-denominator obstruction on
the cube-free part of the original multiplier. -/
theorem target_iff_no_small_cube_remainder (del : DelaunayOrderUnitTheorem) :
    (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3 ∣ D) ∧ x^3+1=D*y^3 ∧
      ∀ a c : ℕ, 0<a → 0<c → c^3≤D^2 → ¬ ((D:ℤ)*c^3-a^3) ∣ 3*(a:ℤ)*c := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,fun _ _ ha hc hb =>
      no_multiplier_of_small_cube_denominator del hDx hy he ha hc hb⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

/-- PARI/GP with proof flag 1 solved all 26 nontrivial cube classes
supported on 2, 3 and 193. For X³-DY³=1, the only entries other than
(1,0) are (-1,-1) at D=2 and (-2,-1) at D=9. A reproducible query is
`fordiv(1158^2,d,if(d>1,print(d," ",thue(thueinit(x^3-d,1),1))))`.
The completeness of the PARI results is the explicit hypothesis below.
The cube extraction and the exclusion of the entire prime support follow in Lean. -/
theorem no_multiplier_supported_on_2_3_193
    (table : ∀ D : ℕ, 1<D → D∣1158^2 → ∀ A B : ℤ, A^3-(D:ℤ)*B^3=1 →
      B=0 ∨ (D=2 ∧ A= -1) ∨ (D=9 ∧ A= -2))
    {x y d : ℕ} (hdx : d<x) (hy : 0<y) (he : x^3+1=d*y^3)
    (hsupport : ∀ p : ℕ, p.Prime → p∣d → p∣1158) : False := by
  have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at he
  obtain ⟨D,s,hdS,hcf⟩ := extract_cubes hd
  have hdD : D∣d := ⟨s^3,hdS⟩
  have hDx := (Nat.le_of_dvd hd hdD).trans_lt hdx
  have hD : D≠0 := by rintro rfl; simp at hdS; omega
  have hs : 0<s := by by_contra! h; simp [show s=0 by omega] at hdS; omega
  let v := s*y
  have hv : 0<v := Nat.mul_pos hs hy
  have hq : x^3+1=D*v^3 := by rw [he,hdS]; dsimp [v]; ring
  have hD1 : D≠1 := by
    rintro rfl
    exact fermatLastTheoremThree x 1 v (by omega) one_ne_zero hv.ne' (by simpa using hq)
  have hDS : D∣1158^2 := by
    apply (Nat.factorization_prime_le_iff_dvd hD (by decide)).mp
    intro p hp
    by_cases hpD : p∣D
    · have hS := hp.factorization_pos_of_dvd (by decide : 1158≠0) (hsupport p hp (hpD.trans hdD))
      have h₃ : D.factorization p<3 := by
        by_contra! h
        exact hcf p hp ((hp.pow_dvd_iff_le_factorization hD).mpr h)
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpD]
  have hqZ : (x:ℤ)^3+1=(D:ℤ)*(v:ℤ)^3 := by exact_mod_cast hq
  have hcase := table D (by omega) hDS (-(x:ℤ)) (-(v:ℤ)) (by linear_combination -hqZ)
  omega

set_option maxRecDepth 10000 in
/-- For all four cofactors from the prime 439 the norm equation has no
admissible second coordinate. Only the cofactor coordinate is bounded
here, independently of the unknown x and v. -/
theorem no_quadratic_cofactor_at_439 {m : ℕ}
    (hm : m∈({439,1317,192721,578163} : Finset ℕ)) (x v : ℕ) : x^2-x+1≠m*v^3 := by
  intro hq
  obtain ⟨A,B,L,hN,hB,_⟩ := cofactor_norm_cube_test hq
  obtain ⟨hb,hr,hsq⟩ := norm_second_coordinate_bound hN hB
  have hmle : m≤578163 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    omega
  have hbnd : B.natAbs≤878 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 879≤B.natAbs by omega) 2
    omega
  let j : Fin 49 := ⟨B.natAbs/18,by omega⟩
  have hj : B.natAbs∈({18*(j:ℕ)+1,18*(j:ℕ)+17} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    dsimp only [j]
    omega
  let mods := ({27,7,17,19,11,13} : Finset ℕ)
  let possible (n : ℕ) := ∀ p∈mods, ∃ a : Fin 27, (a:ℕ)^2%p=n%p
  have necessary : possible (4*m-3*B.natAbs^2) := by
    intro p hp
    have hpr : 0<p ∧ p≤27 := by
      simp only [mods,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    let z := (4*m-3*B.natAbs^2).sqrt
    refine ⟨⟨z%p,(Nat.mod_lt _ hpr.1).trans_le hpr.2⟩,?_⟩
    change (z%p)^2%p=(4*m-3*B.natAbs^2)%p
    rw [← Nat.pow_mod z 2 p]
    exact congrArg (·%p) hsq
  have check : ∀ i : Fin 49, ∀ b∈({18*(i:ℕ)+1,18*(i:ℕ)+17} : Finset ℕ),
      ∀ M∈({439,1317,192721,578163} : Finset ℕ), 3*b^2≤4*M →
        ¬ possible (4*M-3*b^2) := by
    dsimp only [possible,mods]
    decide
  exact check j B.natAbs hj m hm hb necessary

/-- When one prime is allowed on the quadratic side of the cube-free
multiplier, exactly four nontrivial quadratic cofactors have to be ruled out. -/
theorem quadratic_cube_of_single_split_prime {q x y d : ℕ} (hp : q.Prime)
    (excluded : ∀ m∈({q,3*q,q^2,3*q^2} : Finset ℕ), ∀ x v : ℕ, x^2-x+1≠m*v^3)
    (hdx : d<x)
    (he : x^3+1=d*y^3) (hs : ∀ p : ℕ, p.Prime → p∣d → p%3=1 → p=q) :
    Nat.gcd 3 (x+1)=1 ∧ ∃ v : ℕ, 1<v ∧ x^2-x+1=v^3 := by
  have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at he
  obtain ⟨D,s,hdS,hcf⟩ := extract_cubes hd
  have hdD : D∣d := ⟨s^3,hdS⟩
  have hDx := (Nat.le_of_dvd hd hdD).trans_lt hdx
  have hq : x^3+1=D*(s*y)^3 := by rw [he,hdS]; ring
  obtain ⟨a,b,_,v,hD,_,_,_,hQ,hv,_,hpr⟩ := multiplier_factorization (by omega) hDx hq
  have hb : b≠0 := by rintro rfl; simp at hQ
  have hbD : b∣D := hD ▸ dvd_mul_left _ _
  have hbp : b∣q^2 := by
    apply (Nat.factorization_prime_le_iff_dvd hb (pow_ne_zero 2 hp.ne_zero)).mp
    intro p hprime
    by_cases hpb : p∣b
    · have hpq : p=q := hs p hprime ((hpb.trans hbD).trans hdD) (hpr p hprime hpb)
      subst p
      have hsmall : b.factorization q<3 := by
        by_contra! h
        exact hcf q hp (((hp.pow_dvd_iff_le_factorization hb).mpr h).trans hbD)
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpb]
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hbp
  have hg := (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (x+1))
  interval_cases i <;> rcases hg with h|h <;> rw [h] at hQ <;> norm_num at hQ
  · exact ⟨h,v,hv,hQ⟩
  · exact (quadratic_not_three_times_cube hv hQ).elim
  all_goals exact (excluded _ (by simp) x v hQ).elim

/-- With no split prime other than 439 in the entire original multiplier,
a solution could only have a pure cube as its quadratic factor and an
unramified linear factor. Arbitrary exponents and inert primes are allowed. -/
theorem quadratic_cube_of_only_split_prime_439 {x y d : ℕ} (hdx : d<x)
    (he : x^3+1=d*y^3) (hs : ∀ p : ℕ, p.Prime → p∣d → p%3=1 → p=439) :
    Nat.gcd 3 (x+1)=1 ∧ ∃ v : ℕ, 1<v ∧ x^2-x+1=v^3 :=
  quadratic_cube_of_single_split_prime (q:=439) (by norm_num)
    (fun _ hm => no_quadratic_cofactor_at_439 hm) hdx he hs

/-- Kernel-checked exclusion for arbitrary multipliers divisible by three
whose only possible prime one modulo three is 439. -/
theorem no_ramified_multiplier_at_439 {x y d : ℕ} (hdx : d<x) (hd : 3∣d)
    (hs : ∀ p : ℕ, p.Prime → p∣d → p%3=1 → p=439) : x^3+1≠d*y^3 := by
  intro he
  have h9 : d%9∈({0,3,4,5,6} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have h := Nat.gcd_eq_left (three_dvd_linear_of_multiplier_mod_nine he h9)
  have := (quadratic_cube_of_only_split_prime_439 hdx he hs).1
  omega

/-- Hoshi's classification excludes a pure quadratic cube for every
website witness. In norm one, the remaining second coordinate equals
one, and the divisor represented at g=1 forces x itself to be 0 or 1. -/
theorem witness_quadratic_not_cube_of_hoshi (table : HoshiParameterList)
    {x y d v : ℕ} (hx : 2≤x) (hdx : d<x) (he : x^3+1=d*y^3) : x^2-x+1≠v^3 := by
  intro hq
  obtain ⟨δ,w,hn,_,hα,hpos⟩ := eisenstein_cube_factorization (m:=1) (by simpa using hq)
  have hN : δ.re^2-δ.re*δ.im+δ.im^2=1 := (norm_coords δ).symm.trans hn
  have h18 := cube_factor_second_mod_eighteen hα
  have him : δ.im=1 := by
    have hle : δ.im≤1 := by
      by_contra! hl
      have hp := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (show 2≤δ.im by omega) 2
      nlinarith only [hp,hN,sq_nonneg (2*δ.re-δ.im)]
    omega
  have hf := (oriented_divisor_determines_witness table hx hdx he
    (by simpa only [mul_comm δ (w^3)] using hα : (⟨(x:ℤ),1⟩ : Eisen)=δ*w^3)
    1 (by simp [him])).1
  simp only [one_pow,mul_one,him,mul_one] at hf
  rw [him] at hN
  have hz : δ.re*(δ.re-1)=0 := by linear_combination hN
  rcases mul_eq_zero.mp hz with h|h <;> omega

/-- Every original witness must have a prime divisor of x-k which is
one modulo three and differs from 439. -/
theorem witness_split_prime_other_than_439 (table : HoshiParameterList) {x y d : ℕ}
    (hdx : d<x) (he : x^3+1=d*y^3) : ∃ p : ℕ, p.Prime ∧ p∣d ∧ p%3=1 ∧ p≠439 := by
  by_contra! hs
  obtain ⟨_,v,_,hq⟩ := quadratic_cube_of_only_split_prime_439 hdx he hs
  have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at he
  exact witness_quadratic_not_cube_of_hoshi table (by omega) hdx he hq

private abbrev CubeMatrix := Matrix (Fin 3) (Fin 3) ℤ

private def cubeMatrix (D a b c : ℤ) : CubeMatrix :=
  !![a,D*c,D*b; b,a,D*c; c,b,a]

private theorem cubeMatrix_pow (D A B : ℤ) (n : ℕ) :
    (cubeMatrix D A B 0)^n =
      let z := binomialPowerCoefficients D A B n
      cubeMatrix D z.1 z.2.1 z.2.2 := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cubeMatrix,binomialPowerCoefficients]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [show (cubeMatrix D A B 0)^(n+1)=(cubeMatrix D A B 0)^n*cubeMatrix D A B 0 from pow_succ _ _,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cubeMatrix,binomialPowerCoefficients,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private theorem cubeMatrix_det (D a b c : ℤ) :
    (cubeMatrix D a b c).det=a^3+D*b^3+D^2*c^3-3*D*a*b*c := by
  simp [cubeMatrix,Matrix.det_fin_three]
  ring

private theorem cubeMatrix_cube (D a b c : ℤ) :
    ((cubeMatrix D a b c)^3) 0 0=(cubeMatrix D a b c).det+9*D*a*b*c := by
  rw [cubeMatrix_det]
  simp [pow_succ,cubeMatrix,Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem binomial_expansion_entry (D A B : ℤ) (n : ℕ) (i : Fin 3) :
    ((cubeMatrix D A B 0)^n) i 0 =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℤ)*A^(n-k)*B^k*((cubeMatrix D 0 1 0)^k) i 0 := by
  let R := cubeMatrix D 0 1 0
  have h : cubeMatrix D A B 0=B • R+A • (1:CubeMatrix) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [R,cubeMatrix]
    ring
  have hc := ((Commute.one_right R).smul_left B).smul_right A
  rw [h,hc.add_pow,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (↑(n.choose k):CubeMatrix)=(n.choose k:ℤ) • (1:CubeMatrix) by simp]
  simp only [_root_.smul_pow,one_pow]
  simp only [Matrix.mul_smul,mul_one]
  simp only [Matrix.smul_apply,smul_eq_mul,R]
  ring

private theorem binomial_entry_initial (D : ℤ) (l : Fin 3) (k : ℕ) (hk : k≤l.val) :
    ((cubeMatrix D 0 1 0)^k) l 0=if k=l.val then 1 else 0 := by
  have h2 : k≤2 := by have := l.isLt; omega
  interval_cases k <;> fin_cases l <;> norm_num [cubeMatrix,Matrix.mul_apply,Fin.sum_univ_three,pow_succ,Matrix.one_apply] at *
  decide

private theorem choose_lt_gap {p k l : ℕ} (hp : 5≤p) (hl : l≤2) (hk : l<k) :
    k.choose l < p^(k-l) := by
  by_cases hs : k≤3
  · interval_cases k <;> interval_cases l <;> first | omega | (apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp _); decide)
  · have h (a : ℕ) : 2^(a+4)<5^(a+2) := by
      induction a with
      | zero => decide
      | succ a ih =>
        calc
          2^(a+1+4)=2^(a+4)*2 := by rw [show a+1+4=a+4+1 by omega,pow_succ]
          _ < 5^(a+2)*2 := by omega
          _ ≤ 5^(a+2)*5 := by omega
          _ = 5^(a+1+2) := (pow_succ 5 (a+2)).symm
    have hg := h (k-4)
    rw [show k-4+4=k by omega,show k-4+2=k-2 by omega] at hg
    exact ((Nat.choose_le_two_pow k l).trans_lt hg).trans_le
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem binomial_tail_dvd {p n k l : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hl : l≤2) (hlk : l<k) (hkn : k≤n) :
    p^((n.choose l).factorization p+1) ∣ n.choose k*p^(k-l) := by
  have hn : n.choose l≠0 := (Nat.choose_pos (by omega)).ne'
  have hk : n.choose k≠0 := (Nat.choose_pos hkn).ne'
  have hc : k.choose l≠0 := (Nat.choose_pos hlk.le).ne'
  have hh : (k.choose l).factorization p<k-l := by
    by_contra! hh
    exact (not_le_of_gt (choose_lt_gap hp5 hl hlk)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hc)
      ((hp.pow_dvd_iff_le_factorization hc).mpr hh))
  have hd : n.choose l ∣ n.choose k*k.choose l := ⟨_,Nat.choose_mul hlk.le⟩
  have he := (Nat.factorization_le_iff_dvd hn (Nat.mul_ne_zero hk hc)).mpr hd p
  rw [Nat.factorization_mul hk hc,Finsupp.add_apply] at he
  apply (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hk (pow_ne_zero _ hp.ne_zero))).mpr
  rw [Nat.factorization_mul hk (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one]
  omega

private theorem binomial_column_ne_zero {p x y n : ℕ} {D : ℤ} (l : Fin 3)
    (hp : p.Prime) (hp5 : 5≤p) (hpy : p∣y) (hy : y≠0) (hpx : ¬p∣x)
    (hln : l.val≤n) : ((cubeMatrix D (-(x:ℤ)) (y:ℤ) 0)^n) l 0≠0 := by
  let L := l.val
  let e := (n.choose L).factorization p+1
  let Q : ℤ := (y:ℤ)^L*(p:ℤ)^e
  let f (k : ℕ) : ℤ := (n.choose k:ℤ)*(-(x:ℤ))^(n-k)*(y:ℤ)^k*((cubeMatrix D 0 1 0)^k) l 0
  have hl : L≤2 := by dsimp [L]; have := l.isLt; omega
  have hsum := binomial_expansion_entry D (-(x:ℤ)) (y:ℤ) n l
  change _=∑ k ∈ Finset.range (n+1), f k at hsum
  have hmain : f L=(y:ℤ)^L*((n.choose L:ℤ)*(-(x:ℤ))^(n-L)) := by
    dsimp only [f]
    rw [binomial_entry_initial D l L le_rfl,if_pos rfl]
    ring
  have htail : Q ∣ ∑ k ∈ (Finset.range (n+1)).erase L, f k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hk
    have hkn : k≤n := by simpa using hr
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := binomial_entry_initial D l k h.le
      rw [if_neg hne] at hh
      simp [f,hh]
    · have hd := (binomial_tail_dvd hp hp5 hl h hkn).trans
          (Nat.mul_dvd_mul_left (n.choose k) (pow_dvd_pow_of_dvd hpy (k-L)))
      obtain ⟨z,hz⟩ := (show (p:ℤ)^e ∣ (n.choose k:ℤ)*(y:ℤ)^(k-L) by exact_mod_cast hd)
      refine ⟨z*(-(x:ℤ))^(n-k)*((cubeMatrix D 0 1 0)^k) l 0,?_⟩
      dsimp only [f,Q]
      rw [show (y:ℤ)^k=(y:ℤ)^(k-L)*(y:ℤ)^L by rw [← pow_add]; congr 1; omega]
      linear_combination (y:ℤ)^L*(-(x:ℤ))^(n-k)*((cubeMatrix D 0 1 0)^k) l 0*hz
  intro hz
  have hz' := Finset.sum_erase_add (Finset.range (n+1)) f (show L∈Finset.range (n+1) by simpa [L] using hln)
  rw [← hsum,hz] at hz'
  have hd : Q ∣ f L := by rw [show f L= -(∑ k ∈ (Finset.range (n+1)).erase L, f k) by omega]; exact dvd_neg.mpr htail
  rw [hmain] at hd
  obtain ⟨z,hz⟩ := hd
  have hc : (p:ℤ)^e ∣ (n.choose L:ℤ)*(-(x:ℤ))^(n-L) := by
    refine ⟨z,mul_left_cancel₀ (a:=(y:ℤ)^L) (pow_ne_zero _ (by exact_mod_cast hy)) ?_⟩
    simpa only [Q,mul_assoc] using hz
  have H := Int.natAbs_dvd_natAbs.mpr hc
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at H
  have hcop := ((hp.coprime_iff_not_dvd.mpr hpx).pow_left e).pow_right (n-L)
  have ho := hcop.dvd_of_dvd_mul_right H
  have H' := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hln).ne').mp ho
  dsimp only [e,L] at H'
  omega

/-- In the order with r³=D, the only positive power of the witness unit
-x + y r with constant coordinate one is its cube. -/
theorem witness_unit_constant_one_iff {D x y : ℕ} (hDx : D<x)
    (he : x^3+1=D*y^3) (n : ℕ) :
    (binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) n).1=1 ↔ n=0 ∨ n=3 := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hy : y≠0 := by rintro rfl; simp at he
  have hlarge : x^2<y^3 := by
    by_contra! h
    have H := Nat.mul_le_mul hDx.le h
    nlinarith only [he,H]
  obtain ⟨p,_,hp,_,_,hpy,_,hp3,hpQ,_,_⟩ := split_primes (by omega)
    (show y^3 ∣ x^3+1 from ⟨D,by rw [he,mul_comm]⟩) hlarge
  have hp5 : 5≤p := by have := hp.two_le; by_contra! h; interval_cases p <;> norm_num at *
  have hQ := (dvd_pow_self p (by decide : 3≠0)).trans hpQ
  obtain ⟨ho,hpx0⟩ := quadratic_order hp (by omega) hQ
  have hz : (y:ZMod p)=0 := (ZMod.natCast_eq_zero_iff y p).mpr hpy
  have hpx : ¬p∣x := by
    intro h
    exact hpx0 (by rw [(ZMod.natCast_eq_zero_iff x p).mpr h,neg_zero])
  have hmod (j : ℕ) :
      ((binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) j).1 : ZMod p)=(-(x:ZMod p))^j := by
    induction j with
    | zero => simp [binomialPowerCoefficients]
    | succ j ih => simp [binomialPowerCoefficients,hz,ih,pow_succ,mul_comm]
  let M := cubeMatrix (D:ℤ) (-(x:ℤ)) (y:ℤ) 0
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hdet : M.det=1 := by dsimp only [M]; rw [cubeMatrix_det]; linear_combination -heZ
  have hentry (k : ℕ) : (M^k) 0 0=(binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) k).1 := by
    dsimp only [M]; rw [cubeMatrix_pow]; rfl
  constructor
  · intro h
    have hmul : 3∣n := by
      rw [← ho]
      apply orderOf_dvd_of_pow_eq_one
      rw [← hmod,h]
      norm_num
    obtain ⟨m,rfl⟩ := hmul
    by_contra! hnot
    have hm : 2 ≤ m := by omega
    let z := binomialPowerCoefficients (D:ℤ) (-(x:ℤ)) (y:ℤ) m
    have hzM : M^m=cubeMatrix (D:ℤ) z.1 z.2.1 z.2.2 := cubeMatrix_pow _ _ _ _
    have hN : (cubeMatrix (D:ℤ) z.1 z.2.1 z.2.2).det=1 := by rw [← hzM,Matrix.det_pow,hdet,one_pow]
    have HC := cubeMatrix_cube (D:ℤ) z.1 z.2.1 z.2.2
    rw [hN,← hzM,← pow_mul,Nat.mul_comm m 3,hentry,h] at HC
    have hn (l : Fin 3) : (cubeMatrix (D:ℤ) z.1 z.2.1 z.2.2) l 0≠0 := by
      rw [← hzM]
      exact binomial_column_ne_zero l hp hp5 hpy hy hpx (by have := l.isLt; omega)
    have hn0 : z.1≠0 := hn 0
    have hn1 : z.2.1≠0 := hn 1
    have hn2 : z.2.2≠0 := hn 2
    have hzero : 9*(D:ℤ)*z.1*z.2.1*z.2.2=0 := by linarith only [HC]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
      (by exact_mod_cast hd.ne')) hn0) hn1) hn2) hzero
  · rintro (rfl|rfl)
    · rfl
    · rw [← hentry,show M^3=(cubeMatrix (D:ℤ) (-(x:ℤ)) (y:ℤ) 0)^3 by rfl,cubeMatrix_cube]
      simpa only [mul_zero,add_zero] using hdet

/-- For a website witness, all the rational approximations satisfying
Dc³−a³ ∣ 3ac are multiples of (x,y). The denominator c is unrestricted. -/
theorem witness_rational_cube_remainder_iff (del : DelaunayOrderUnitTheorem)
    {D x y a c : ℕ} (hDx : D<x) (he : x^3+1=D*y^3) (ha : 0<a) (hc : 0<c) :
    ((D:ℤ)*c^3-a^3) ∣ 3*(a:ℤ)*c ↔
      ∃ s : ℕ, 0<s ∧ a=s*x ∧ c=s*y ∧ s∣3*x*y := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨_,n,hn,hnp⟩ := rational_cube_gap_and_power del (by omega : 2≤x) hy he ha hc hk
    have hn3 := (witness_unit_constant_one_iff hDx he n).mp (congrArg Prod.fst hnp)
    rw [show n=3 by omega] at hnp
    have h1 := congrArg (fun z : ℤ × ℤ × ℤ => z.2.1) hnp
    have h2 := congrArg (fun z : ℤ × ℤ × ℤ => z.2.2) hnp
    norm_num [binomialPowerCoefficients] at h1 h2
    have hkn : k≠0 := by
      intro h0
      have hpos : 0<3*(a:ℤ)*c := by positivity
      rw [h0,mul_zero] at hk
      exact hpos.ne' hk
    have hcross : (a:ℤ)*y=c*x := by
      apply mul_left_cancel₀ (a:=k) hkn
      linear_combination -(y:ℤ)*h1-(x:ℤ)*h2
    have hxy : a*y=c*x := by exact_mod_cast hcross
    have hcop : x.Coprime y := by
      apply Nat.coprime_of_dvd
      intro p hp hpx hpy
      have hp0 := hpx.trans (dvd_pow_self x (by decide : 3≠0))
      have hp1 : p∣x^3+1 := he ▸ dvd_mul_of_dvd_right
        (hpy.trans (dvd_pow_self y (by decide : 3≠0))) D
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub hp1 hp0)
    have hxa := hcop.dvd_of_dvd_mul_right (show x∣a*y by rw [hxy]; exact dvd_mul_left x c)
    obtain ⟨s,hsx⟩ := hxa
    have has : a=s*x := by rw [hsx,Nat.mul_comm]
    have hcs : c=s*y := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<x)
      rw [← hxy,has]
      ring
    have hs : 0<s := by by_contra! h; simp [show s=0 by omega] at has; omega
    refine ⟨s,hs,has,hcs,?_⟩
    rw [has,hcs] at hk
    push_cast at hk
    have hR : (D:ℤ)*((s:ℤ)*y)^3-((s:ℤ)*x)^3=(s:ℤ)^3 := by linear_combination -(s:ℤ)^3*heZ
    rw [hR] at hk
    apply Int.natCast_dvd_natCast.mp
    refine ⟨k,?_⟩
    push_cast
    apply mul_left_cancel₀ (a:=(s:ℤ)^2) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
    linear_combination hk
  · rintro ⟨s,_,rfl,rfl,k,hk⟩
    have hK : 3*(x:ℤ)*y=(s:ℤ)*k := by exact_mod_cast hk
    refine ⟨k,?_⟩
    push_cast
    linear_combination (s:ℤ)^2*hK+(s:ℤ)^3*k*heZ

/-- A square of the multiplier cannot occur on the other side of
either signed binomial cubic equation, even at arbitrarily large bases. -/
theorem witness_excludes_squared_multiplier (del : DelaunayOrderUnitTheorem)
    {D x y : ℕ} (hDx : D<x) (he : x^3+1=D*y^3) {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    u^3+1≠D^2*v^3 ∧ u^3≠D^2*v^3+1 := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hcf (s : ℕ) : D≠s^3 := by
    rintro rfl
    have hs : s≠0 := by rintro rfl; simp at hd
    have hy : y≠0 := by rintro rfl; simp at he
    exact fermatLastTheoremThree x 1 (s*y) (by omega) one_ne_zero (Nat.mul_ne_zero hs hy) (by simpa [mul_pow] using he)
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hsign (h : (u:ℤ)^3-(D:ℤ)^2*(v:ℤ)^3=1 ∨ (u:ℤ)^3-(D:ℤ)^2*(v:ℤ)^3= -1) : False := by
    let a := D*v
    have hR : (D:ℤ)*u^3-(a:ℤ)^3=(D:ℤ)*((u:ℤ)^3-(D:ℤ)^2*(v:ℤ)^3) := by dsimp [a]; ring
    have hdvd : ((D:ℤ)*u^3-(a:ℤ)^3) ∣ 3*(a:ℤ)*u := by
      rw [hR]
      rcases h with h|h <;> rw [h] <;> dsimp only [a] <;> push_cast
      · exact ⟨3*(v:ℤ)*u,by ring⟩
      · exact ⟨-3*(v:ℤ)*u,by ring⟩
    obtain ⟨s,hs,ha,hc,_⟩ := (witness_rational_cube_remainder_iff del hDx he
      (show 0<a from Nat.mul_pos hd hv) hu).mp hdvd
    have hcube : (D:ℤ)*u^3-(a:ℤ)^3=(s:ℤ)^3 := by
      rw [ha,hc]; push_cast; linear_combination -(s:ℤ)^3*heZ
    rw [hR] at hcube
    rcases h with h|h <;> rw [h] at hcube
    · exact hcf s (by exact_mod_cast (show (D:ℤ)=(s:ℤ)^3 by simpa using hcube))
    · have : 0<(s:ℤ)^3 := by positivity
      have : 0<(D:ℤ) := by exact_mod_cast hd
      linarith only [hcube,‹0<(s:ℤ)^3›,‹0<(D:ℤ)›]
  constructor
  · intro h
    have H : (u:ℤ)^3+1=(D:ℤ)^2*(v:ℤ)^3 := by exact_mod_cast h
    exact hsign (Or.inr (by linarith only [H]))
  · intro h
    have H : (u:ℤ)^3=(D:ℤ)^2*(v:ℤ)^3+1 := by exact_mod_cast h
    exact hsign (Or.inl (by linarith only [H]))

/-- The original target with both signed equations for D² excluded. -/
theorem target_iff_excludes_squared_multiplier (del : DelaunayOrderUnitTheorem) :
    (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3∣D) ∧ x^3+1=D*y^3 ∧
      ∀ u v : ℕ, 0<u → 0<v → u^3+1≠D^2*v^3 ∧ u^3≠D^2*v^3+1 := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,fun _ _ hu hv => witness_excludes_squared_multiplier del hDx he hu hv⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

private theorem cubeMatrix_mul (D a b c i j k : ℤ) :
    cubeMatrix D a b c*cubeMatrix D i j k=cubeMatrix D
      (a*i+D*(b*k+c*j)) (a*j+b*i+D*c*k) (a*k+b*j+c*i) := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [cubeMatrix,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private theorem cubic_coordinate_size_identity {D : ℕ} {r : ℝ} (hr3 : r^3=(D:ℝ))
    {a b c : ℤ} (hn : a^3+(D:ℤ)*b^3+(D:ℤ)^2*c^3-3*D*a*b*c=1) :
    3*((a:ℝ)+b*r+c*r^2)*((a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2)=
      ((a:ℝ)+b*r+c*r^2)^3+2 := by
  have hnR : (a:ℝ)^3+(D:ℝ)*(b:ℝ)^3+(D:ℝ)^2*(c:ℝ)^3-3*D*a*b*c=1 := by exact_mod_cast hn
  have hN : (a:ℝ)^3+((b:ℝ)*r)^3+((c:ℝ)*r^2)^3-3*a*(b*r)*(c*r^2)=1 := by
    calc
      _ = (a:ℝ)^3+(b:ℝ)^3*r^3+(c:ℝ)^3*(r^3)^2-3*a*b*c*r^3 := by ring
      _ = _ := by rw [hr3]; linear_combination hnR
  linear_combination 2*hN

set_option maxRecDepth 20000 in
private theorem norm_one_slice_at_17_20 {D : ℕ} (hD : D=17 ∨ D=20) {r : ℝ} (hr3 : r^3=(D:ℝ)) (hr : 5/2<r) {a b c : ℤ}
    (hn : a^3+(D:ℤ)*b^3+(D:ℤ)^2*c^3-3*D*a*b*c=1)
    (ht0 : 1/1250<(a:ℝ)+b*r+c*r^2) (ht1 : (a:ℝ)+b*r+c*r^2≤1) :
    (a=1 ∧ b=0 ∧ c=0) ∨ (D=17 ∧ a=18 ∧ b= -7 ∧ c=0) ∨ (D=20 ∧ a= -19 ∧ b=7 ∧ c=0) := by
  let t : ℝ := a+b*r+c*r^2
  let S : ℝ := (a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2
  change 1/1250<t at ht0
  change t≤1 at ht1
  have hID : 3*t*S=t^3+2 := cubic_coordinate_size_identity hr3 hn
  have H : S<834 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h (show 0≤t by linarith)
    have h2 : t^2≤1 := by simpa using pow_le_pow_left₀ (show 0≤t by linarith) ht1 2
    have hpow : t^3≤t := by rw [pow_succ]; simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (show 0≤t by linarith)
    nlinarith only [hID,hm,hpow,ht0]
  dsimp only [S] at H
  have bd (q v w : ℝ) (h : q^2+v^2+w^2<834) : |q|<29 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sq_abs]; nlinarith only [h,sq_nonneg v,sq_nonneg w]
  have ha29 := bd a ((b:ℝ)*r) ((c:ℝ)*r^2) H
  have hb29 := bd ((b:ℝ)*r) a ((c:ℝ)*r^2) (by linarith only [H])
  have hc29 := bd ((c:ℝ)*r^2) a ((b:ℝ)*r) (by linarith only [H])
  rw [abs_mul,abs_of_pos (by linarith : 0<r)] at hb29
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)] at hc29
  have hb12 : |(b:ℝ)|<12 := by
    by_contra! h
    nlinarith only [hb29,mul_le_mul_of_nonneg_right h (by linarith : 0≤r),hr]
  have hc5 : |(c:ℝ)|<5 := by
    by_contra! h
    have h6 : 6<r^2 := by nlinarith only [hr,sq_nonneg (r-5/2)]
    nlinarith only [hc29,mul_le_mul_of_nonneg_right h (sq_nonneg r),h6]
  have haZ : -29<a ∧ a<29 := by exact_mod_cast (abs_lt.mp ha29)
  have hbZ : -12<b ∧ b<12 := by exact_mod_cast (abs_lt.mp hb12)
  have hcZ : -5<c ∧ c<5 := by exact_mod_cast (abs_lt.mp hc5)
  have tab : ∀ d∈({17,20}:Finset ℕ), ∀ A∈Finset.Icc (-28:ℤ) 28, ∀ B∈Finset.Icc (-11:ℤ) 11,
      ∀ C∈Finset.Icc (-4:ℤ) 4, A^3+(d:ℤ)*B^3+(d:ℤ)^2*C^3-3*d*A*B*C=1 →
        (A=1 ∧ B=0 ∧ C=0) ∨ (d=17 ∧ A=18 ∧ B= -7 ∧ C=0) ∨ (d=20 ∧ A= -19 ∧ B=7 ∧ C=0) := by decide
  exact tab D (by simpa using hD) a (Finset.mem_Icc.mpr (by omega)) b (Finset.mem_Icc.mpr (by omega))
    c (Finset.mem_Icc.mpr (by omega)) hn

private def cubeValue (r : ℝ) (a b c : ℤ) : ℝ := a+b*r+c*r^2

private theorem cubeValue_mul {D : ℕ} {r : ℝ} (hr3 : r^3=(D:ℝ)) (a b c i j k : ℤ) :
    cubeValue r (a*i+D*(b*k+c*j)) (a*j+b*i+D*c*k) (a*k+b*j+c*i)=
      cubeValue r a b c*cubeValue r i j k := by
  dsimp [cubeValue]
  push_cast
  linear_combination -((b:ℝ)*k+c*j+c*k*r)*hr3

private theorem cubic_power_of_interval {D : ℕ} {A B C X Y Z : ℤ} {r : ℝ}
    (hr3 : r^3=(D:ℝ)) (hn : (cubeMatrix D A B C).det=1) (hM : (cubeMatrix D X Y Z).det=1)
    (hu : 0<cubeValue r A B C) (hu1 : cubeValue r A B C<1)
    (he0 : 0<cubeValue r X Y Z) (he1 : cubeValue r X Y Z≤1)
    (hslice : ∀ a b c : ℤ, (cubeMatrix D a b c).det=1 →
      cubeValue r A B C<cubeValue r a b c → cubeValue r a b c≤1 → a=1 ∧ b=0 ∧ c=0) :
    ∃ n : ℕ, cubeMatrix D X Y Z=(cubeMatrix D A B C)^n := by
  let u := cubeValue r A B C
  let i := A^2-D*B*C
  let j := (D:ℤ)*C^2-A*B
  let k := B^2-A*C
  let v := cubeValue r i j k
  let e := cubeValue r X Y Z
  have H := cubeMatrix_det (D:ℤ) A B C
  have hi : i*A+D*(j*C+k*B)=1 := by dsimp [i,j,k]; linear_combination hn-H
  have hj : i*B+j*A+D*k*C=0 := by dsimp [i,j,k]; ring
  have hk : i*C+j*B+k*A=0 := by dsimp [i,j,k]; ring
  have huv : u*v=1 := by
    have h := cubeValue_mul hr3 i j k A B C
    rw [hi,hj,hk] at h
    simpa only [u,v,mul_comm,show cubeValue r 1 0 0=1 by simp [cubeValue]] using h.symm
  have hv : 0<v := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hu.le h
    linarith
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one he0 he1 hu hu1
  have hpow : u^n*v^n=1 := by rw [← mul_pow,huv,one_pow]
  have hvn := pow_pos hv n
  have htlo : u<e*v^n := by
    have h := mul_lt_mul_of_pos_right hlo hvn
    change u^(n+1)*v^n<e*v^n at h
    rwa [pow_succ' u n,mul_assoc,hpow,mul_one] at h
  have hthi : e*v^n≤1 := by simpa only [hpow] using mul_le_mul_of_nonneg_right (show e≤u^n from hhi) hvn.le
  let M := cubeMatrix D X Y Z
  let U := cubeMatrix D A B C
  let V := cubeMatrix D i j k
  have hI : cubeMatrix (D:ℤ) 1 0 0=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [cubeMatrix]
  have hVU : V*U=1 := by dsimp only [V,U]; rw [cubeMatrix_mul,hi,hj,hk,hI]
  have hdetV : V.det=1 := by simpa only [Matrix.det_mul,show U.det=1 from hn,mul_one,Matrix.det_one] using congrArg Matrix.det hVU
  have hrepr (m : ℕ) : ∃ a b c : ℤ, M*V^m=cubeMatrix D a b c ∧ cubeValue r a b c=e*v^m := by
    induction m with
    | zero => exact ⟨X,Y,Z,by simp [M],by simp [e]⟩
    | succ m ih =>
      obtain ⟨a,b,c,hmat,hval⟩ := ih
      refine ⟨a*i+D*(b*k+c*j),a*j+b*i+D*c*k,a*k+b*j+c*i,?_,?_⟩
      · rw [pow_succ,← mul_assoc,hmat]
        exact cubeMatrix_mul _ _ _ _ _ _ _
      · rw [cubeValue_mul hr3,hval,pow_succ v m,← mul_assoc]
  obtain ⟨a,b,c,hmat,hval⟩ := hrepr n
  have hN : (cubeMatrix D a b c).det=1 := by
    rw [← hmat,Matrix.det_mul,Matrix.det_pow,show M.det=1 from hM,hdetV,one_pow,mul_one]
  obtain ⟨rfl,rfl,rfl⟩ := hslice a b c hN (hval ▸ htlo) (hval ▸ hthi)
  have hInv (m : ℕ) : V^m*U^m=1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        _ = V^m*(V*U)*U^m := by rw [pow_succ V m,pow_succ' U m]; simp only [mul_assoc]
        _ = _ := by rw [hVU,mul_one,ih]
  refine ⟨n,?_⟩
  calc
    M = M*(V^n*U^n) := by rw [hInv,mul_one]
    _ = U^n := by rw [← mul_assoc,hmat,hI,one_mul]

private theorem cube_unit_is_power {D : ℕ} {A B X Y : ℤ} {r : ℝ} (hr3 : r^3=(D:ℝ))
    (hn : A^3+(D:ℤ)*B^3=1) (hM : X^3+(D:ℤ)*Y^3=1)
    (hu : 0<(A:ℝ)+B*r) (hu1 : (A:ℝ)+B*r<1) (he0 : 0<(X:ℝ)+Y*r) (he1 : (X:ℝ)+Y*r≤1)
    (hslice : ∀ a b c : ℤ, a^3+(D:ℤ)*b^3+(D:ℤ)^2*c^3-3*D*a*b*c=1 →
      (A:ℝ)+B*r<(a:ℝ)+b*r+c*r^2 → (a:ℝ)+b*r+c*r^2≤1 → a=1 ∧ b=0 ∧ c=0) :
    ∃ n : ℕ, cubeMatrix D X Y 0=(cubeMatrix D A B 0)^n := by
  apply cubic_power_of_interval hr3 (by simpa [cubeMatrix_det] using hn) (by simpa [cubeMatrix_det] using hM)
  · simpa [cubeValue] using hu
  · simpa [cubeValue] using hu1
  · simpa [cubeValue] using he0
  · simpa [cubeValue] using he1
  · intro a b c h h0 h1
    exact hslice a b c ((cubeMatrix_det _ _ _ _).symm.trans h) (by simpa [cubeValue] using h0) h1

private theorem seven_unit_power_second_ne_zero {D : ℤ} {w n : ℕ}
    (hw7 : ¬7∣w) (hn : 2≤n) : ((cubeMatrix D (w:ℤ) (-7) 0)^n) 2 0≠0 := by
  let U := cubeMatrix D (w:ℤ) (-7) 0
  have hne := binomial_column_ne_zero (D:=D) (x:=w) (y:=7) (n:=n) (p:=7) (2:Fin 3)
    (by decide) (by decide) dvd_rfl (by decide) hw7 hn
  have hneg : cubeMatrix D (-(w:ℤ)) (7:ℤ) 0= -U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,cubeMatrix]
  change ((cubeMatrix D (-(w:ℤ)) 7 0)^n) 2 0≠0 at hne
  rw [hneg] at hne
  change (U^n) 2 0≠0
  rcases Nat.even_or_odd n with hf|hf
  · rwa [hf.neg_pow] at hne
  · simpa only [hf.neg_pow,Matrix.neg_apply,neg_ne_zero] using hne

private theorem binomial_at_17_20 {D x y : ℕ} {A B : ℤ}
    (hab : (D=17 ∧ A=18 ∧ B= -7) ∨ (D=20 ∧ A= -19 ∧ B=7))
    (he : x^3+1=D*y^3) : -(x:ℤ)=A ∧ (y:ℤ)=B := by
  have hd : 0<D := by omega
  have hx : 0<x := by
    by_contra! h
    simp [show x=0 by omega] at he
    rcases hab with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  let r := (D:ℝ)^((3:ℝ)⁻¹)
  have hrpos : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have hr3 : r^3=(D:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hrlo : (5/2:ℝ)<r := by
    apply lt_of_pow_lt_pow_left₀ 3 hrpos.le
    rw [hr3]
    rcases hab with ⟨h,_,_⟩|⟨h,_,_⟩ <;> rw [h] <;> norm_num
  have hrhi : r<3 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [hr3]
    rcases hab with ⟨h,_,_⟩|⟨h,_,_⟩ <;> rw [h] <;> norm_num
  let u := (A:ℝ)+B*r
  let v := (A:ℝ)^2-A*B*r+B^2*r^2
  have huv : u*v=1 := by
    dsimp only [u,v]
    rcases hab with ⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩ <;> rw [h] at hr3 <;> push_cast <;> push_cast at hr3
    · linear_combination -343*hr3
    · linear_combination 343*hr3
  have hV : 1<v ∧ v<1250 := by
    have h9 := pow_lt_pow_left₀ hrhi hrpos.le (by decide : 2≠0)
    dsimp only [v]
    rcases hab with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> push_cast <;> constructor <;>
      nlinarith only [hrpos,hrhi,sq_nonneg r,h9]
  have hu : 0<u := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith only [hV.1] : 0≤v)
    linarith
  have hu1 : u<1 := by have := mul_lt_mul_of_pos_left hV.1 hu; linarith
  have hsmall : 1/1250<u := by have := mul_lt_mul_of_pos_left hV.2 hu; linarith
  have heR : (x:ℝ)^3+1=(D:ℝ)*(y:ℝ)^3 := by exact_mod_cast he
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hY : ((y:ℝ)*r)^3=(x:ℝ)^3+1 := by rw [mul_pow,hr3,heR,mul_comm]
  obtain ⟨he0,he1,_⟩ := direct_binomial_unit_size (by exact_mod_cast hx : 0<(x:ℝ)) (by positivity) hY
  have hS (a b c : ℤ) (hn : a^3+(D:ℤ)*b^3+(D:ℤ)^2*c^3-3*D*a*b*c=1)
      (hl : u<(a:ℝ)+b*r+c*r^2) (hh : (a:ℝ)+b*r+c*r^2≤1) : a=1 ∧ b=0 ∧ c=0 := by
    obtain H|⟨h,rfl,rfl,rfl⟩|⟨h,rfl,rfl,rfl⟩ := norm_one_slice_at_17_20 (by omega) hr3 hrlo hn (hsmall.trans hl) hh
    · exact H
    all_goals dsimp only [u] at hl; rcases hab with ⟨h',rfl,rfl⟩|⟨h',rfl,rfl⟩ <;> first | omega | (norm_num at hl)
  have hN : A^3+(D:ℤ)*B^3=1 := by rcases hab with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  have hneg : (-(x:ℤ))^3+(D:ℤ)*(y:ℤ)^3=1 := by linear_combination -heZ
  obtain ⟨n,hP⟩ := cube_unit_is_power hr3 hN hneg hu hu1 (by push_cast; linarith only [he0])
    (by push_cast; linarith only [he1]) hS
  have hn : n=1 := by
    have h0 : n≠0 := by
      intro hn
      have H := congrArg (fun T : CubeMatrix => T 1 0) hP
      rw [hn,pow_zero] at H
      change (y:ℤ)=0 at H
      omega
    by_contra! h1
    have hn2 : 2≤n := by omega
    have hz := congrArg (fun T : CubeMatrix => T 2 0) hP
    change 0=((cubeMatrix D A B 0)^n) 2 0 at hz
    rcases hab with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact seven_unit_power_second_ne_zero (D:=17) (w:=18) (by decide) hn2 hz.symm
    · exact binomial_column_ne_zero (D:=20) (x:=19) (y:=7) (n:=n) (p:=7) (2:Fin 3)
        (by decide) (by decide) dvd_rfl (by decide) (by decide) hn2 hz.symm
  rw [hn,pow_one] at hP
  exact ⟨congrArg (fun T : CubeMatrix => T 0 0) hP,congrArg (fun T : CubeMatrix => T 1 0) hP⟩

/-- For the two multipliers in the original post, the sole nonnegative
integral point of the positive-sign equation is (D,x,y)=(20,19,7). -/
theorem positive_points_at_17_20 {D x y : ℕ} (hD : D=17 ∨ D=20) :
    x^3+1=D*y^3 ↔ D=20 ∧ x=19 ∧ y=7 := by
  constructor
  · intro he
    rcases hD with rfl|rfl
    · obtain ⟨_,h⟩ := binomial_at_17_20 (A:=18) (B:= -7) (Or.inl ⟨rfl,rfl,rfl⟩) he
      omega
    · obtain ⟨h,h'⟩ := binomial_at_17_20 (A:= -19) (B:=7) (Or.inr ⟨rfl,rfl,rfl⟩) he
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

/-- Attaching any cube to either multiplier still gives no website witness. -/
theorem no_witness_in_cube_classes_17_20 {D d x y s : ℕ}
    (hD : D=17 ∨ D=20) (hd : d=D*s^3) (hdx : d<x) : x^3+1≠d*y^3 := by
  intro he
  have hn : x^3+1=D*(s*y)^3 := by rw [he,hd]; ring
  obtain ⟨rfl,rfl,hs⟩ := (positive_points_at_17_20 hD).mp hn
  have hpos : 0<s := by by_contra! h; simp [show s=0 by omega] at hs
  have h20 : 20≤d := by rw [hd]; exact Nat.le_mul_of_pos_right _ (pow_pos hpos 3)
  omega

/-- Remove both cube classes exhibited by the original post from the exact
website target, without any extra number-theoretic hypothesis. -/
theorem target_iff_excludes_17_20 : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3∣D) ∧
      x^3+1=D*y^3 ∧ D≠17 ∧ D≠20 := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    have H (h : D=17 ∨ D=20) : False :=
      no_witness_in_cube_classes_17_20 (s:=1) h (by simp) hDx he
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,fun h => H (Or.inl h),fun h => H (Or.inr h)⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

private theorem norm_one_slice_at_seven {D w : ℕ} {r : ℝ} (hr3 : r^3=(D:ℝ))
    (hr : 12≤r) (hw : w^3=343*D+1) {a b c : ℤ}
    (hn : a^3+(D:ℤ)*b^3+(D:ℤ)^2*c^3-3*D*a*b*c=1)
    (ht0 : (w:ℝ)-7*r<(a:ℝ)+b*r+c*r^2) (ht1 : (a:ℝ)+b*r+c*r^2≤1) :
    a=1 ∧ b=0 ∧ c=0 := by
  let u := (w:ℝ)-7*r
  let v := (w:ℝ)^2+7*w*r+49*r^2
  let t := (a:ℝ)+b*r+c*r^2
  let S := (a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2
  change u<t at ht0
  change t≤1 at ht1
  have hrpos : 0<r := by linarith
  have hwR : (w:ℝ)^3=343*(D:ℝ)+1 := by exact_mod_cast hw
  have hwZ : (w:ℤ)^3=343*(D:ℤ)+1 := by exact_mod_cast hw
  have hwp : 0<w := by by_contra! h; simp [show w=0 by omega] at hw
  have hW : (w:ℝ)^3=(7*r)^3+1 := by linear_combination hwR-343*hr3
  obtain ⟨hu,hu1,huBound⟩ := direct_binomial_unit_size (by positivity : 0<7*r) (by positivity : 0<(w:ℝ)) hW
  change 0<u at hu
  change u<1 at hu1
  change 3*(7*r)^2*u<1 at huBound
  have ht : 0<t := hu.trans ht0
  have huv : u*v=1 := by dsimp [u,v]; linear_combination hwR-343*hr3
  have hv : 0<v := by dsimp [v]; positivity
  have hwr : (w:ℝ)<8*r := by dsimp [u] at hu1; linarith
  have hvmax : v<169*r^2 := by
    have hh := pow_lt_pow_left₀ hwr (by positivity : 0≤(w:ℝ)) (by decide : 2≠0)
    have hh' := mul_lt_mul_of_pos_right hwr hrpos
    dsimp [v]; nlinarith only [hh,hh']
  have hr2 : 144≤r^2 := by
    calc (144:ℝ)=12^2 := by norm_num
         _ ≤ r^2 := pow_le_pow_left₀ (by norm_num) hr 2
  have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.le ht1 2
  have ht3 : t^3≤t := by rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right ht2 ht.le
  have hID : 3*t*S=t^3+2 := cubic_coordinate_size_identity hr3 hn
  have hS : S<113*r^2 := by
    by_contra! h
    have h1 := mul_lt_mul_of_pos_right ht0 hv
    rw [huv] at h1
    nlinarith only [hID,ht3,h1,mul_lt_mul_of_pos_left hvmax ht,
      mul_le_mul_of_nonneg_left h ht.le,mul_nonneg ht.le (show 0≤r^2-1 by linarith)]
  dsimp only [S] at hS
  have hc0 : c=0 := by
    by_contra h
    have hz : 0<c^2 := sq_pos_of_ne_zero h
    have hc : (1:ℝ)≤(c:ℝ)^2 := by exact_mod_cast (show 1≤c^2 by omega)
    nlinarith only [hS,sq_nonneg (a:ℝ),sq_nonneg ((b:ℝ)*r),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (r^2)),mul_le_mul_of_nonneg_right hr2 (sq_nonneg r),hr2]
  subst c
  simp [t] at ht0
  simp at hS
  simp only [zero_pow (by decide : 3≠0),mul_zero,add_zero,sub_zero] at hn
  by_cases hb0 : b=0
  · subst b
    simp only [zero_pow (by decide : 3≠0),mul_zero,add_zero] at hn
    exact ⟨(show Odd 3 by decide).pow_injective (by simpa using hn : a^3=(1:ℤ)^3),rfl,rfl⟩
  have hBz : 0<b^2 := sq_pos_of_ne_zero hb0
  have hb1 : (1:ℝ)≤(b:ℝ)^2 := by exact_mod_cast (show 1≤b^2 by omega)
  have hb11 : |(b:ℝ)|<11 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤11) h 2
    rw [sq_abs] at hh
    nlinarith only [hS,sq_nonneg (a:ℝ),mul_le_mul_of_nonneg_right hh (sq_nonneg r),hr2]
  let z := (a:ℝ)+b*r
  have hzp : 0<z := hu.trans ht0
  have hnR : (a:ℝ)^3+(D:ℝ)*(b:ℝ)^3=1 := by exact_mod_cast hn
  have hprod : z*((a:ℝ)^2-a*(b*r)+(b*r)^2)=1 := by dsimp [z]; linear_combination hnR+(b:ℝ)^3*hr3
  have hf : 100≤4*((a:ℝ)^2-a*(b*r)+(b*r)^2) := by
    nlinarith only [sq_nonneg (2*(a:ℝ)-b*r),mul_le_mul_of_nonneg_right hb1 (sq_nonneg r),hr2]
  have hzt : z<1/16 := by nlinarith only [hprod,mul_le_mul_of_nonneg_left hf hzp.le]
  have hut : u<1/32 := by
    nlinarith only [huBound,mul_le_mul_of_nonneg_right hr2 hu.le,hu]
  have hcross : |7*(a:ℝ)+(w:ℝ)*b|<1 := calc
    _ = |7*z+(b:ℝ)*u| := by dsimp [z,u]; congr 1; ring
    _ ≤ |7*z|+|(b:ℝ)*u| := abs_add_le _ _
    _ < 1 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7),abs_of_pos hzp,abs_of_pos hu]
      nlinarith only [hzt,hut,mul_lt_mul_of_pos_right hb11 hu]
  have hcrossZ : -(1:ℤ)<7*a+(w:ℤ)*b ∧ 7*a+(w:ℤ)*b<1 := by exact_mod_cast abs_lt.mp hcross
  have hzero : 7*a+(w:ℤ)*b=0 := by omega
  have hratio : 7*a= -(w:ℤ)*b := by linear_combination hzero
  have hEq := congrArg (fun t : ℤ => t^3) hratio
  have hB : b^3=(-7:ℤ)^3 := by linear_combination hEq-343*hn-b^3*hwZ
  have hb : b= -7 := (show Odd 3 by decide).pow_injective hB
  rw [hb] at hcrossZ ht0
  have ha : a=(w:ℤ) := by omega
  rw [ha] at ht0
  dsimp only [u] at ht0
  push_cast at ht0
  linarith only [ht0]

/-- A negative-sign solution with denominator 7 eliminates the entire
positive-sign equation once the real cube root of D is at least 12. -/
theorem no_multiplier_of_seven_negative_point {D w : ℕ} (hD : 1728≤D)
    (hw : w^3=343*D+1) (x y : ℕ) : x^3+1≠D*y^3 := by
  intro he
  have hd : 0<D := by omega
  have hx : 0<x := by
    by_contra! h
    have H : 1=D*y^3 := by simpa [show x=0 by omega] using he
    have := Nat.le_of_dvd (by decide : 0<(1:ℕ)) (show D∣1 from ⟨y^3,H⟩)
    omega
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  have hwp : 0<w := by by_contra! h; simp [show w=0 by omega] at hw
  have hw7 : ¬7∣w := by
    intro h
    have h₁ := h.trans (dvd_pow_self w (by decide : 3≠0))
    rw [hw] at h₁
    omega
  let r := (D:ℝ)^((3:ℝ)⁻¹)
  have hrpos : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have hr3 : r^3=(D:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hr : 12≤r := by
    by_contra! h
    have H := pow_lt_pow_left₀ h hrpos.le (by decide : 3≠0)
    rw [hr3] at H
    have hdR : (1728:ℝ)≤D := by exact_mod_cast hD
    norm_num at H
    linarith
  have hwR : (w:ℝ)^3=343*(D:ℝ)+1 := by exact_mod_cast hw
  have hwZ : (w:ℤ)^3=343*(D:ℤ)+1 := by exact_mod_cast hw
  have heR : (x:ℝ)^3+1=(D:ℝ)*(y:ℝ)^3 := by exact_mod_cast he
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hW : (w:ℝ)^3=(7*r)^3+1 := by linear_combination hwR-343*hr3
  have heY : ((y:ℝ)*r)^3=(x:ℝ)^3+1 := by rw [mul_pow,hr3,heR,mul_comm]
  obtain ⟨hu,hu1,_⟩ := direct_binomial_unit_size (by positivity : 0<7*r) (by positivity : 0<(w:ℝ)) hW
  obtain ⟨he0,he1,_⟩ := direct_binomial_unit_size (by exact_mod_cast hx : 0<(x:ℝ)) (by positivity) heY
  have hN : (w:ℤ)^3+(D:ℤ)*(-7:ℤ)^3=1 := by linear_combination hwZ
  have hM : (-(x:ℤ))^3+(D:ℤ)*(y:ℤ)^3=1 := by linear_combination -heZ
  obtain ⟨n,hP⟩ := cube_unit_is_power hr3 hN hM (by push_cast; linarith only [hu])
    (by push_cast; linarith only [hu1]) (by push_cast; linarith only [he0])
    (by push_cast; linarith only [he1]) (fun _ _ _ hn hL hT =>
      norm_one_slice_at_seven hr3 hr hw hn (by push_cast at hL; linarith only [hL]) hT)
  have hn : 2≤n := by
    by_contra! h
    have h := congrArg (fun T : CubeMatrix => T 1 0) hP
    interval_cases n <;> norm_num [cubeMatrix] at h <;> omega
  have hzero := congrArg (fun T : CubeMatrix => T 2 0) hP
  exact seven_unit_power_second_ne_zero (D:=(D:ℤ)) hw7 hn hzero.symm

/-- The point (18,7) in the original negative-sign equation extends to
all w=18+343n. No multiplier in the resulting infinite family works
in the positive-sign equation, for any x and y. -/
theorem no_multiplier_from_18_mod_343 (n x y : ℕ) :
    x^3+1≠(117649*n^3+18522*n^2+972*n+17)*y^3 := by
  cases n with
  | zero =>
    norm_num
    intro he
    have := (positive_points_at_17_20 (D:=17) (Or.inl rfl)).mp he
    omega
  | succ n =>
    apply no_multiplier_of_seven_negative_point (w:=18+343*(n+1))
    · have h : 1≤(n+1)^3 := Nat.one_le_pow _ _ (by omega)
      omega
    · ring

private theorem common_cubic_unit_powers {D : ℕ} {r : ℝ} (hr : 1<r) (hr3 : r^3=(D:ℝ))
    {X Y Z A B C : ℤ} (hM : (cubeMatrix D X Y Z).det=1) (hN : (cubeMatrix D A B C).det=1)
    (he : 0<cubeValue r X Y Z) (he1 : cubeValue r X Y Z<1)
    (hf : 0<cubeValue r A B C) (hf1 : cubeValue r A B C<1) :
    ∃ m n : ℕ, 0 < m ∧ 0<n ∧ (cubeMatrix D X Y Z)^m=(cubeMatrix D A B C)^n := by
  classical
  let e := cubeValue r X Y Z
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (1/e))
  have hL1 : (1:ℝ)<L := (le_max_left _ _).trans_lt hL
  have heL : 1<e*(L:ℝ) := by
    have h := (div_lt_iff₀ he).mp ((le_max_right 1 (1/e)).trans_lt hL)
    simpa only [e,mul_comm] using h
  have hr2 : 1<r^2 := by simpa using pow_lt_pow_left₀ hr (by norm_num) (by decide : 2≠0)
  let box := Finset.Icc (-(L:ℤ)) (L:ℤ)
  let val (z : ℤ × ℤ × ℤ) := cubeValue r z.1 z.2.1 z.2.2
  let units := (box ×ˢ (box ×ˢ box)).filter (fun z =>
    (cubeMatrix D z.1 z.2.1 z.2.2).det=1 ∧ e≤val z ∧ val z<1)
  have enter {a b c : ℤ} (hn : (cubeMatrix D a b c).det=1)
      (hl : e≤cubeValue r a b c) (hh : cubeValue r a b c<1) : (a,b,c)∈units := by
    let S := (a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2
    let t := cubeValue r a b c
    have ht : 0<t := he.trans_le hl
    have hID := cubic_coordinate_size_identity hr3 ((cubeMatrix_det _ _ _ _).symm.trans hn)
    change 3*t*S=t^3+2 at hID
    have ht3 : t^3≤1 := by simpa using pow_le_pow_left₀ ht.le hh.le 3
    have hS : S<(L:ℝ) := by
      by_contra! h
      have h1 := mul_le_mul_of_nonneg_left h ht.le
      have h2 := mul_le_mul_of_nonneg_right hl (show (0:ℝ)≤L by positivity)
      nlinarith only [hID,h1,h2,heL,ht3]
    have bound (z : ℤ) (hz : (z:ℝ)^2≤S) : z∈box := by
      have hlt : |(z:ℝ)|<(L:ℝ) := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        rw [sq_abs]
        exact (hz.trans_lt hS).trans_le (by nlinarith only [hL1,sq_nonneg ((L:ℝ)-1)])
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_lt.mp hlt).1.le,by exact_mod_cast (abs_lt.mp hlt).2.le⟩
    have hscale (z s : ℝ) (hs : 1 ≤ s) : z^2≤(z*s)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hs,sq_nonneg (s-1)])
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bound a ?_,Finset.mem_product.mpr
      ⟨bound b ?_,bound c ?_⟩⟩,hn,hl,hh⟩ <;> dsimp only [S]
    · nlinarith only [sq_nonneg ((b:ℝ)*r),sq_nonneg ((c:ℝ)*r^2)]
    · nlinarith only [hscale b r hr.le,sq_nonneg (a:ℝ),sq_nonneg ((c:ℝ)*r^2)]
    · nlinarith only [hscale c (r^2) hr2.le,sq_nonneg (a:ℝ),sq_nonneg ((b:ℝ)*r)]
  obtain ⟨⟨a,b,c⟩,hmem,hmax⟩ := units.exists_max_image val ⟨(X,Y,Z),enter hM le_rfl he1⟩
  obtain ⟨_,hn,hl,hh⟩ := Finset.mem_filter.mp hmem
  have hs (i j k : ℤ) (h : (cubeMatrix D i j k).det=1)
      (hlo : cubeValue r a b c<cubeValue r i j k) (hhi : cubeValue r i j k≤1) :
      i=1 ∧ j=0 ∧ k=0 := by
    rcases lt_or_eq_of_le hhi with hlt|h1
    · exact (hlo.not_ge (hmax (i,j,k) (enter h (hl.trans hlo.le) hlt))).elim
    have hi := cubic_coordinate_size_identity hr3 ((cubeMatrix_det _ _ _ _).symm.trans h)
    change 3*cubeValue r i j k*((i:ℝ)^2+((j:ℝ)*r)^2+((k:ℝ)*r^2)^2)=_ at hi
    change (i:ℝ)+j*r+k*r^2=1 at h1
    rw [show cubeValue r i j k=1 from h1,h1] at hi
    have kill (z : ℤ) (s : ℝ) (hS : 1 < s) (hz : ((z:ℝ)*s)^2≤1) : z=0 := by
      by_contra hz0
      have hz2 := sq_pos_of_ne_zero hz0
      have hR : (1:ℝ)≤(z:ℝ)^2 := by exact_mod_cast (show 1≤z^2 by omega)
      have := mul_le_mul_of_nonneg_right hR (sq_nonneg s)
      nlinarith only [this,hz,hS,sq_nonneg (s-1)]
    have hj := kill j r hr (by nlinarith only [hi,sq_nonneg (i:ℝ),sq_nonneg ((k:ℝ)*r^2)])
    have hk := kill k (r^2) hr2 (by nlinarith only [hi,sq_nonneg (i:ℝ),sq_nonneg ((j:ℝ)*r)])
    simp only [hj,hk,Int.cast_zero,zero_mul,add_zero] at h1
    exact ⟨by exact_mod_cast h1,hj,hk⟩
  obtain ⟨i,hEi⟩ := cubic_power_of_interval hr3 hn hM (he.trans_le hl) hh he he1.le hs
  obtain ⟨j,hFj⟩ := cubic_power_of_interval hr3 hn hN (he.trans_le hl) hh hf hf1.le hs
  have away {x y z : ℤ} (hlt : cubeValue r x y z<1) : cubeMatrix D x y z≠1 := by
    intro hm
    have h1 := congrArg (fun T : CubeMatrix => T 0 0) hm
    have h2 := congrArg (fun T : CubeMatrix => T 1 0) hm
    have h3 := congrArg (fun T : CubeMatrix => T 2 0) hm
    change x=1 at h1
    change y=0 at h2
    change z=0 at h3
    simp [cubeValue,h1,h2,h3] at hlt
  have hi : i≠0 := by intro h; rw [h,pow_zero] at hEi; exact away he1 hEi
  have hj : j≠0 := by intro h; rw [h,pow_zero] at hFj; exact away hf1 hFj
  exact ⟨j,i,by omega,by omega,by rw [hEi,hFj,← pow_mul,← pow_mul,Nat.mul_comm i j]⟩

private theorem cube_root_power_entry (D : ℤ) (l : Fin 3) (k : ℕ) :
    ((cubeMatrix D 0 1 0)^k) l 0=if k%3=l.val then D^(k/3) else 0 := by
  let R := cubeMatrix D 0 1 0
  have h2 : R^2=cubeMatrix D 0 0 1 := by dsimp only [R]; rw [pow_two,cubeMatrix_mul]; simp
  have h3 : R^3=D • (1:CubeMatrix) := by
    rw [pow_succ R 2,h2,show R=cubeMatrix D 0 1 0 from rfl,cubeMatrix_mul]
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [cubeMatrix]
  have hpow : R^k=D^(k/3) • R^(k%3) := calc
    _ = (R^3)^(k/3)*R^(k%3) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
    _ = _ := by rw [h3]; simp only [_root_.smul_pow,one_pow,Matrix.smul_mul,one_mul]
  have hsmall (j : ℕ) (hj : j≤2) : (R^j) l 0=if j=l.val then 1 else 0 := by
    interval_cases j <;> simp only [pow_zero,pow_one,h2] <;> fin_cases l <;> norm_num [R,cubeMatrix,Matrix.one_apply]
  change (R^k) l 0=_
  rw [hpow,Matrix.smul_apply,smul_eq_mul,hsmall (k%3) (by omega)]
  split <;> simp

private theorem odd_ramified_index {p k : ℕ} (hp : p.Prime) (hodd : p≠2)
    (hk1 : k≠1) (hk : k%3=1 ∨ k%3=2) :
    k.factorization p + (if k%3=1 then 1 else 0) ≤ k/3 := by
  have hk0 : k≠0 := by omega
  by_cases h3 : p=3
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3∣k)]
    split <;> omega
  have hp5 : 5≤p := by have := hp.two_le; by_contra! h; interval_cases p <;> norm_num at *
  have hpow (j : ℕ) : 3*j+4<5^(j+1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ 5 (j+1)]
      omega
  have ord (i : ℕ) (hi : k<p^i) : k.factorization p < i := by
    by_contra! h
    exact hi.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) ((hp.pow_dvd_iff_le_factorization hk0).mpr h))
  split
  · rename_i h1
    have hj : k/3-1+1=k/3 := by omega
    have H := hpow (k/3-1)
    rw [hj] at H
    have := ord (k/3) ((show k<5^(k/3) by omega).trans_le (Nat.pow_le_pow_left hp5 _))
    omega
  · have hz := ord (k/3+1) ((show k<5^(k/3+1) by have := hpow (k/3); omega).trans_le (Nat.pow_le_pow_left hp5 _))
    omega

private theorem ramified_choose_term {D B : ℤ} {p n k j t : ℕ} (hp : p.Prime)
    (hD : (p:ℤ)∣D) (hB : B≠0) (hk0 : 0<k) (hkn : k≤n) (hord : k.factorization p+t≤j) :
    (p:ℤ)^((n*B.natAbs).factorization p+t) ∣ (n.choose k:ℤ)*B*D^j := by
  have hnb : n*B.natAbs≠0 := Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hB)
  have hcb : n.choose k*B.natAbs≠0 := Nat.mul_ne_zero (Nat.choose_pos hkn).ne' (Int.natAbs_ne_zero.mpr hB)
  have hbin : n.choose k*k=n*(n-1).choose (k-1) := by simpa using (Nat.choose_mul (n:=n) (k:=k) (s:=1) hk0)
  have hdvd : n*B.natAbs ∣ (n.choose k*B.natAbs)*k := by
    refine ⟨(n-1).choose (k-1),?_⟩
    linear_combination B.natAbs*hbin
  have hle := (Nat.factorization_le_iff_dvd hnb (Nat.mul_ne_zero hcb hk0.ne')).mpr hdvd p
  rw [Nat.factorization_mul hcb hk0.ne',Finsupp.add_apply] at hle
  have hpwr : p^((n*B.natAbs).factorization p+t) ∣ n.choose k*B.natAbs*p^j := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hcb (pow_ne_zero _ hp.ne_zero))).mpr
    rw [Nat.factorization_mul hcb (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one]
    omega
  have hpD : p∣D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hD
  have hmul := hpwr.trans (Nat.mul_dvd_mul_left (n.choose k*B.natAbs) (pow_dvd_pow_of_dvd hpD j))
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using hmul

private theorem ramified_binomial_term {D A B : ℤ} {p n k j t : ℕ} (hp : p.Prime)
    (hD : (p:ℤ)∣D) (hB : B≠0) (hk0 : 0<k) (hkn : k≤n) (hord : k.factorization p+t≤j) :
    (p:ℤ)^((n*B.natAbs).factorization p+t) ∣ (n.choose k:ℤ)*A^(n-k)*B^k*D^j := by
  obtain ⟨z,hz⟩ := ramified_choose_term hp hD hB hk0 hkn hord
  refine ⟨z*A^(n-k)*B^(k-1),?_⟩
  rw [show B^k=B*B^(k-1) by rw [← pow_succ']; congr 1; omega]
  linear_combination A^(n-k)*B^(k-1)*hz

private theorem ramified_binomial_columns {D A B : ℤ} {p n : ℕ}
    (hp : p.Prime) (hodd : p≠2) (hD : (p:ℤ)∣D) (hA : ¬(p:ℤ)∣A) (hB : B≠0) (hn : 0<n) :
    let M := (cubeMatrix D A B 0)^n
    let e := (n*B.natAbs).factorization p
    (¬(p:ℤ)^(e+1)∣M 1 0) ∧ (p:ℤ)^e∣M 2 0 := by
  let f (k : ℕ) : ℤ := (n.choose k:ℤ)*A^(n-k)*B^k*D^(k/3)
  let e := (n*B.natAbs).factorization p
  let g (l k : ℕ) : ℤ := if k%3=l then f k else 0
  have he (l : Fin 3) : ((cubeMatrix D A B 0)^n) l 0=∑ k ∈ Finset.range (n+1), g l.val k := by
    rw [binomial_expansion_entry]
    apply Finset.sum_congr rfl
    intro k hk
    rw [cube_root_power_entry]
    by_cases h : k%3=l.val <;> simp [h,g,f]
  have ht {k : ℕ} (hk : k∈Finset.range (n+1)) (hk1 : k≠1) (hm : k%3=1 ∨ k%3=2) :
      (p:ℤ)^(e+(if k%3=1 then 1 else 0)) ∣ f k :=
    ramified_binomial_term hp hD hB (by omega) (by simpa using hk) (odd_ramified_index hp hodd hk1 hm)
  dsimp only
  constructor
  · intro hdvd
    rw [he] at hdvd
    change (p:ℤ)^(e+1) ∣ ∑ k ∈ Finset.range (n+1), g 1 k at hdvd
    have htail : (p:ℤ)^(e+1) ∣ ∑ k ∈ (Finset.range (n+1)).erase 1, g 1 k := by
      apply Finset.dvd_sum
      intro k hk
      obtain ⟨h1,hk⟩ := Finset.mem_erase.mp hk
      by_cases h : k%3=1
      · simpa only [g,if_pos h] using ht hk h1 (Or.inl h)
      · simp [g,h]
    have hmain := dvd_sub hdvd htail
    rw [← Finset.sum_erase_add (Finset.range (n+1)) (g 1) (show 1∈Finset.range (n+1) by simpa using hn),
      add_sub_cancel_left] at hmain
    change (p:ℤ)^(e+1)∣f 1 at hmain
    simp only [f,Nat.choose_one_right,pow_one,show 1/3=0 by decide,pow_zero,mul_one] at hmain
    have hAbs := Int.natAbs_dvd_natAbs.mpr hmain
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hAbs
    have hcop := ((hp.coprime_iff_not_dvd.mpr (show ¬p∣A.natAbs by simpa using (Int.natAbs_dvd_natAbs.not.mpr hA))).pow_left (e+1)).pow_right (n-1)
    have hbad := hcop.dvd_of_dvd_mul_right (show p^(e+1)∣(n*B.natAbs)*A.natAbs^(n-1) by
      convert hAbs using 1
      ring)
    have HH := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn.ne' (Int.natAbs_ne_zero.mpr hB))).mp hbad
    dsimp only [e] at HH
    omega
  · rw [he]
    apply Finset.dvd_sum
    intro k hk
    change (p:ℤ)^e∣g 2 k
    by_cases h : k%3=2
    · have h1 : k%3≠1 := by omega
      simpa only [g,if_pos h,if_neg h1,add_zero,e]
        using ht hk (by omega) (Or.inr h)
    · simp [g,h]

private theorem companion_matrix_power (D a b : ℤ) (n : ℕ) :
    (cubeMatrix D a 0 b)^n =
      let z := binomialPowerCoefficients (D^2) a b n
      cubeMatrix D z.1 (D*z.2.2) z.2.1 := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cubeMatrix,binomialPowerCoefficients]
  | succ n ih =>
    rw [show (cubeMatrix D a 0 b)^(n+1)=(cubeMatrix D a 0 b)^n*cubeMatrix D a 0 b from pow_succ _ _,ih]
    dsimp only
    rw [cubeMatrix_mul]
    simp only [binomialPowerCoefficients,mul_zero,add_zero,zero_add]
    congr 1 <;> ring

private theorem disjoint_ramified_powers {D A B E F : ℤ} {p m n : ℕ}
    (hp : p.Prime) (hodd : p≠2) (hD : (p:ℤ)∣D)
    (hA : ¬(p:ℤ)∣A) (hE : ¬(p:ℤ)∣E) (hB : B≠0) (hF : F≠0) (hm : 0 < m) (hn : 0<n) :
    (cubeMatrix D A B 0)^m≠(cubeMatrix D E 0 F)^n := by
  intro h
  let e := (m*B.natAbs).factorization p
  let f := (n*F.natAbs).factorization p
  obtain ⟨hL1,hL2⟩ := ramified_binomial_columns hp hodd hD hA hB hm
  obtain ⟨hR1,hR2⟩ := ramified_binomial_columns hp hodd (hD.trans (dvd_pow_self D (by decide : 2≠0))) hE hF hn
  have hr1 : ((cubeMatrix D E 0 F)^n) 1 0=D*((cubeMatrix (D^2) E F 0)^n) 2 0 := by
    rw [companion_matrix_power,cubeMatrix_pow]; rfl
  have hr2 : ((cubeMatrix D E 0 F)^n) 2 0=((cubeMatrix (D^2) E F 0)^n) 1 0 := by
    rw [companion_matrix_power,cubeMatrix_pow]; rfl
  rcases le_or_gt e f with hef|hfe
  · apply hL1
    rw [h,hr1]
    have H := mul_dvd_mul hD hR2
    rw [← pow_succ' (p:ℤ) f] at H
    exact (pow_dvd_pow (p:ℤ) (show e+1≤f+1 by omega)).trans H
  · apply hR1
    rw [← hr2,← h]
    exact (pow_dvd_pow (p:ℤ) (show f+1≤e by omega)).trans hL2

/-- At an odd ramified prime, the two signed companion equations for D²
are incompatible with a positive solution for D. There is no height bound. -/
theorem no_squared_multiplier_at_odd_prime {D x y p : ℕ} (hp : p.Prime) (hodd : p≠2)
    (hpd : p∣D) (hx : 0<x) (hy : 0<y) (he : x^3+1=D*y^3)
    {u v : ℕ} (hu : 0<u) (hv : 0<v) : u^3+1≠D^2*v^3 ∧ u^3≠D^2*v^3+1 := by
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hd1 : 1<D := hp.one_lt.trans_le (Nat.le_of_dvd hd hpd)
  let r := (D:ℝ)^((3:ℝ)⁻¹)
  have hr0 : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have hr3 : r^3=(D:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hr : 1<r := lt_of_pow_lt_pow_left₀ 3 hr0.le (by rw [hr3,one_pow]; exact_mod_cast hd1)
  have hpZ : (p:ℤ)∣D := by exact_mod_cast hpd
  have avoid {a t : ℤ} (h : a^3+(D:ℤ)*t=1) : ¬(p:ℤ)∣a := by
    intro hpa
    have hz := dvd_add (hpa.trans (dvd_pow_self a (by decide : 3≠0))) (dvd_mul_of_dvd_left hpZ t)
    rw [h] at hz
    exact hp.not_dvd_one (by exact_mod_cast hz)
  have heR : (x:ℝ)^3+1=(D:ℝ)*(y:ℝ)^3 := by exact_mod_cast he
  have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
  have hY : ((y:ℝ)*r)^3=(x:ℝ)^3+1 := by rw [mul_pow,hr3,heR,mul_comm]
  obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (by exact_mod_cast hx : 0<(x:ℝ)) (by positivity) hY
  have hM : (-(x:ℤ))^3+(D:ℤ)*(y:ℤ)^3=1 := by linear_combination -heZ
  have hX : (cubeMatrix D (-(x:ℤ)) (y:ℤ) 0).det=1 := by simpa [cubeMatrix_det] using hM
  have hX0 : 0<cubeValue r (-(x:ℤ)) (y:ℤ) 0 := by simp [cubeValue]; linarith only [h0]
  have hX1 : cubeValue r (-(x:ℤ)) (y:ℤ) 0<1 := by simp [cubeValue]; linarith only [h1]
  have impossible {E F : ℤ} (hF : F≠0) (hN : E^3+(D:ℤ)^2*F^3=1)
      (hf0 : 0<cubeValue r E 0 F) (hf1 : cubeValue r E 0 F<1) : False := by
    have hN' : E^3+(D:ℤ)*((D:ℤ)*F^3)=1 := by linear_combination hN
    obtain ⟨m,n,hm,hn,H⟩ := common_cubic_unit_powers hr hr3 hX
      (show (cubeMatrix D E 0 F).det=1 by simpa [cubeMatrix_det] using hN) hX0 hX1 hf0 hf1
    exact disjoint_ramified_powers hp hodd hpZ (avoid hM) (avoid hN') (by exact_mod_cast hy.ne') hF hm hn H
  have hs : ((v:ℝ)*r^2)^3=(D:ℝ)^2*v^3 := calc
    _ = (v:ℝ)^3*(r^3)^2 := by ring
    _ = _ := by rw [hr3,mul_comm]
  constructor
  · intro h
    have hR : (u:ℝ)^3+1=(D:ℝ)^2*(v:ℝ)^3 := by exact_mod_cast h
    have hZ : (u:ℤ)^3+1=(D:ℤ)^2*(v:ℤ)^3 := by exact_mod_cast h
    obtain ⟨h0',h1',_⟩ := direct_binomial_unit_size (by exact_mod_cast hu : 0<(u:ℝ)) (by positivity) (hs.trans hR.symm)
    apply impossible (E:= -(u:ℤ)) (F:=(v:ℤ)) (by exact_mod_cast hv.ne') (by linear_combination -hZ)
    · simp [cubeValue]; linarith only [h0']
    · simp [cubeValue]; linarith only [h1']
  · intro h
    have hR : (u:ℝ)^3=(D:ℝ)^2*(v:ℝ)^3+1 := by exact_mod_cast h
    have hZ : (u:ℤ)^3=(D:ℤ)^2*(v:ℤ)^3+1 := by exact_mod_cast h
    obtain ⟨h0',h1',_⟩ := direct_binomial_unit_size (by positivity : 0<(v:ℝ)*r^2) (by exact_mod_cast hu : 0<(u:ℝ))
      (by rw [hs,hR])
    apply impossible (E:=(u:ℤ)) (F:= -(v:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hv.ne')) (by linear_combination hZ)
    · simp [cubeValue]; linarith only [h0']
    · simp [cubeValue]; linarith only [h1']

private theorem three_lift_entry (M V : CubeMatrix) (l : Fin 3) {n : ℕ} (hn : 0<n) :
    (3:ℤ)^(n.factorization 3+2) ∣ (M*((3:ℤ) • V+1)^n) l 0-M l 0-3*(n:ℤ)*(M*V) l 0 := by
  let f (k : ℕ) : ℤ := (n.choose k:ℤ)*3^k*(M*V^k) l 0
  have he : (M*((3:ℤ) • V+1)^n) l 0=∑ k ∈ Finset.range (n+1), f k := by
    rw [(Commute.one_right ((3:ℤ) • V)).add_pow,Finset.mul_sum,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (↑(n.choose k):CubeMatrix)=(n.choose k:ℤ) • (1:CubeMatrix) by simp]
    simp only [_root_.smul_pow,one_pow,mul_one,Matrix.mul_smul]
    simp only [Matrix.smul_apply,smul_eq_mul,f]
    ring
  let S := (Finset.range (n+1)).erase 0
  have h0 := Finset.sum_erase_add (Finset.range (n+1)) f (show 0∈Finset.range (n+1) by simp)
  have h1 := Finset.sum_erase_add S f (show 1∈S by simp [S,hn])
  have hz : f 0=M l 0 := by simp [f]
  have ho : f 1=3*(n:ℤ)*(M*V) l 0 := by simp only [f,Nat.choose_one_right,pow_one]; ring
  change ∑ k ∈ S, f k + f 0=∑ k ∈ Finset.range (n+1), f k at h0
  rw [show (M*((3:ℤ) • V+1)^n) l 0-M l 0-3*(n:ℤ)*(M*V) l 0=
      ∑ k ∈ S.erase 1, f k by rw [he,← h0,← h1,hz,ho]; ring]
  apply Finset.dvd_sum
  intro k hk
  obtain ⟨hk1,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨hk0,hk⟩ := Finset.mem_erase.mp hk
  have hpow (i : ℕ) : i+2<3^(i+1) := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ 3 (i+1)]; omega
  have hsmall : k<3^(k-1) := by
    have := hpow (k-2)
    simpa only [show k-2+2=k by omega,show k-2+1=k-1 by omega] using this
  have hfac : k.factorization 3+2≤k := by
    by_contra! h
    exact hsmall.not_ge (Nat.le_of_dvd (by omega)
      ((Nat.prime_three.pow_dvd_iff_le_factorization hk0).mpr (by omega)))
  have hb := ramified_binomial_term (D:=(3:ℤ)) (A:=(1:ℤ)) (B:=(1:ℤ)) (n:=n) (k:=k) (j:=k)
    Nat.prime_three dvd_rfl (by decide) (by omega) (by simpa using hk) hfac
  apply dvd_mul_of_dvd_left _ ((M*V^k) l 0)
  simpa using hb

private theorem cube_two_power_entry {n : ℕ} (hn : 2≤n) (l : Fin 3) (hl : l≠0) :
    ((cubeMatrix 2 (-1) 1 0)^n) l 0≠0 := by
  let U := cubeMatrix 2 (-1) 1 0
  let V := cubeMatrix 2 0 1 (-1)
  have hU : U^3=(3:ℤ) • V+1 := by decide
  let q := n/3
  let i : Fin 3 := ⟨n%3,by omega⟩
  have hi : n=(i:ℕ)+3*q := by dsimp [i,q]; omega
  by_cases hq : q=0
  · have hn2 : n=2 := by have := i.isLt; omega
    rw [hn2]
    fin_cases l <;> first | exact (hl rfl).elim | decide
  have E := three_lift_entry (U^(i:ℕ)) V l (Nat.pos_of_ne_zero hq)
  have hp : U^n=U^(i:ℕ)*((3:ℤ) • V+1)^q := by rw [← hU,← pow_mul,← pow_add,← hi]
  rw [← hp] at E
  change (U^n) l 0≠0
  intro hf
  rw [hf,zero_sub] at E
  have tab : ∀ j l : Fin 3, l≠0 → (¬(3:ℤ)∣(U^(j:ℕ)) l 0) ∨
      ((U^(j:ℕ)) l 0=0 ∧ ¬(3:ℤ)∣(U^(j:ℕ)*V) l 0) := by decide
  let T := (U^(i:ℕ)*V) l 0
  rcases tab i l hl with H|⟨H,HT⟩
  · have HD := (dvd_pow_self (3:ℤ) (by omega : q.factorization 3+2≠0)).trans E
    apply H
    have hD : (3:ℤ)∣3*(q:ℤ)*T := ⟨(q:ℤ)*T,by ring⟩
    change (3:ℤ)∣ -((U^(i:ℕ)) l 0)-3*(q:ℤ)*T at HD
    exact dvd_neg.mp ((dvd_sub_left hD).mp HD)
  · rw [H,neg_zero,zero_sub,dvd_neg] at E
    change (3:ℤ)^(q.factorization 3+2)∣3*(q:ℤ)*T at E
    have Hab := Int.natAbs_dvd_natAbs.mpr E
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide] at Hab
    have hA : 3^(q.factorization 3+1)∣q*T.natAbs := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
      rw [← pow_succ',← Nat.mul_assoc]
      exact Hab
    have h3T : ¬3∣T.natAbs := by simpa using (Int.natAbs_dvd_natAbs.not.mpr HT)
    have hqD := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3T).pow_left (q.factorization 3+1)).dvd_of_dvd_mul_right hA
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hq).mp hqD
    omega

private theorem cube_two_unit_slice {r : ℝ} (hr3 : r^3=2) (hr : 5/4<r)
    {a b c : ℤ} (hn : (cubeMatrix 2 a b c).det=1)
    (hl : cubeValue r (-1) 1 0<cubeValue r a b c) (hh : cubeValue r a b c≤1) :
    a=1 ∧ b=0 ∧ c=0 := by
  let t := cubeValue r a b c
  let S := (a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2
  have hr1 : 1<r := by linarith
  have hr2 : 1<r^2 := by simpa using pow_lt_pow_left₀ hr1 (by norm_num) (by decide : 2≠0)
  have hlo : 1/4<t := by
    have h : -1+r<t := by simpa [cubeValue,t] using hl
    linarith only [h,hr]
  have ht : 0<t := by linarith
  have hN := (cubeMatrix_det _ _ _ _).symm.trans hn
  have hID := cubic_coordinate_size_identity (D:=2) (by simpa using hr3) hN
  change 3*t*S=t^3+2 at hID
  have H : S<4 := by
    by_contra! h
    have ht3 : t^3≤1 := by simpa using pow_le_pow_left₀ ht.le hh 3
    nlinarith only [hID,ht3,hlo,mul_le_mul_of_nonneg_left h ht.le]
  have bounds (z : ℤ) (hz : (z:ℝ)^2≤S) : z∈Finset.Icc (-1:ℤ) 1 := by
    have hab : |(z:ℝ)|<2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_abs]; nlinarith only [hz,H])
    have h : -(2:ℤ)<z ∧ z<2 := by exact_mod_cast abs_lt.mp hab
    exact Finset.mem_Icc.mpr (by omega)
  have sc (v s : ℝ) (hs : 1 ≤ s) : v^2≤(v*s)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg v) (by nlinarith only [hs,sq_nonneg (s-1)])
  have ha := bounds a (by dsimp [S]; nlinarith only [sq_nonneg ((b:ℝ)*r),sq_nonneg ((c:ℝ)*r^2)])
  have hb := bounds b (by dsimp [S]; nlinarith only [sc b r hr1.le,sq_nonneg (a:ℝ),sq_nonneg ((c:ℝ)*r^2)])
  have hc := bounds c (by dsimp [S]; nlinarith only [sc c (r^2) hr2.le,sq_nonneg (a:ℝ),sq_nonneg ((b:ℝ)*r)])
  have tab : ∀ i∈Finset.Icc (-1:ℤ) 1, ∀ j∈Finset.Icc (-1:ℤ) 1, ∀ k∈Finset.Icc (-1:ℤ) 1,
      i^3+2*j^3+2^2*k^3-3*2*i*j*k=1 → (i=1 ∧ j=0 ∧ k=0) ∨
      (i= -1 ∧ j=1 ∧ k=0) ∨ (i=1 ∧ j=1 ∧ k=1) := by decide
  rcases tab a ha b hb c hc hN with h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h
  · exact (lt_irrefl _ hl).elim
  · simp [cubeValue] at hh
    linarith only [hh,hr1,hr2]

/-- The positive-sign equations for multipliers 2 and 4 have just one
nonnegative integral point, (D,x,y)=(2,1,1). -/
theorem positive_points_at_2_4 {D x y : ℕ} (hD : D=2 ∨ D=4) :
    x^3+1=D*y^3 ↔ D=2 ∧ x=1 ∧ y=1 := by
  constructor
  · intro he
    have hx : 0<x := by
      by_contra! h
      simp [show x=0 by omega] at he
      rcases hD with rfl|rfl <;> omega
    have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
    let r := (2:ℝ)^((3:ℝ)⁻¹)
    have hrpos : 0<r := Real.rpow_pos_of_pos (by norm_num) _
    have hr3 : r^3=2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
    have hr : (5/4:ℝ)<r := lt_of_pow_lt_pow_left₀ 3 hrpos.le (by rw [hr3]; norm_num)
    have hrhi : r<2 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hr3]; norm_num)
    have classify {b c : ℤ} (hz : b=0 ∨ c=0) (hN : (cubeMatrix 2 (-(x:ℤ)) b c).det=1)
        (h0 : 0<cubeValue r (-(x:ℤ)) b c) (h1 : cubeValue r (-(x:ℤ)) b c<1) :
        x=1 ∧ b=1 := by
      have hu0 : 0<cubeValue r (-1) 1 0 := by simp [cubeValue]; linarith only [hr]
      have hu1 : cubeValue r (-1) 1 0<1 := by simp [cubeValue]; linarith only [hrhi]
      obtain ⟨n,hP⟩ := cubic_power_of_interval (D:=2) (by simpa using hr3)
        (show (cubeMatrix 2 (-1) 1 0).det=1 by decide) hN hu0 hu1 h0 h1.le
        (fun _ _ _ hn hl hh => cube_two_unit_slice hr3 hr hn hl hh)
      have hn : n≤1 := by
        by_contra! h
        rcases hz with rfl|rfl
        · have H := congrArg (fun T : CubeMatrix => T 1 0) hP
          exact cube_two_power_entry h 1 (by decide) H.symm
        · have H := congrArg (fun T : CubeMatrix => T 2 0) hP
          exact cube_two_power_entry h 2 (by decide) H.symm
      have ha := congrArg (fun T : CubeMatrix => T 0 0) hP
      have hb := congrArg (fun T : CubeMatrix => T 1 0) hP
      interval_cases n <;> norm_num [cubeMatrix] at ha hb <;> omega
    have heR : (x:ℝ)^3+1=(D:ℝ)*(y:ℝ)^3 := by exact_mod_cast he
    have heZ : (x:ℤ)^3+1=(D:ℤ)*(y:ℤ)^3 := by exact_mod_cast he
    rcases hD with rfl|rfl
    · obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (by exact_mod_cast hx : 0<(x:ℝ)) (by positivity : 0<(y:ℝ)*r)
        (by rw [mul_pow,hr3,heR]; ring)
      have ⟨hX,hY⟩ := classify (b:=(y:ℤ)) (c:=0) (Or.inr rfl)
        (by rw [cubeMatrix_det]; linear_combination -heZ)
        (by simp [cubeValue]; linarith only [h0]) (by simp [cubeValue]; linarith only [h1])
      exact ⟨rfl,hX,by exact_mod_cast hY⟩
    · obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (by exact_mod_cast hx : 0<(x:ℝ)) (by positivity : 0<(y:ℝ)*r^2)
        (show ((y:ℝ)*r^2)^3=(x:ℝ)^3+1 by
          calc _ = (y:ℝ)^3*(r^3)^2 := by ring
               _ = _ := by rw [hr3,heR]; ring)
      have ⟨_,hB⟩ := classify (b:=0) (c:=(y:ℤ)) (Or.inl rfl)
        (by rw [cubeMatrix_det]; linear_combination -heZ)
        (by simp [cubeValue]; linarith only [h0]) (by simp [cubeValue]; linarith only [h1])
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

/-- Some odd prime divides the original multiplier of every witness.
This includes multipliers with arbitrary cube factors. -/
theorem witness_odd_multiplier_prime {d x y : ℕ} (hdx : d<x) (he : x^3+1=d*y^3) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣d := by
  by_contra! hs
  have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at he
  obtain ⟨D,s,hdS,hcf⟩ := extract_cubes hd
  have hDd : D∣d := ⟨s^3,hdS⟩
  have hDx := (Nat.le_of_dvd hd hDd).trans_lt hdx
  have hD : D≠0 := by rintro rfl; simp at hdS; omega
  have hn : x^3+1=D*(s*y)^3 := by rw [he,hdS]; ring
  have h4 : D∣2^2 := by
    apply (Nat.factorization_prime_le_iff_dvd hD (by decide)).mp
    intro p hp
    by_cases hpd : p∣D
    · have hp2 : p=2 := by by_contra h; exact hs p hp h (hpd.trans hDd)
      subst p
      have H : D.factorization 2<3 := by
        by_contra! h
        exact hcf 2 Nat.prime_two ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mpr h)
      rw [Nat.factorization_pow_self Nat.prime_two]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
  interval_cases j
  · norm_num at hn
    have hs : s*y≠0 := by rintro h; simp [h] at hn
    exact fermatLastTheoremThree x 1 (s*y) (by omega) one_ne_zero hs (by simpa using hn)
  · have H := (positive_points_at_2_4 (D:=2) (Or.inl rfl)).mp (by simpa using hn)
    norm_num at hDx
    omega
  · have H := (positive_points_at_2_4 (D:=4) (Or.inr rfl)).mp (by simpa using hn)
    omega

/-- Every original multiplier contains a prime at least five. If three
divides the multiplier, it has a prime one modulo three, hence at least seven. -/
theorem witness_multiplier_prime_ge_five {D x y : ℕ} (hDx : D<x) (he : x^3+1=D*y^3) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p∣D ∧ (3∣D → p%3=1) := by
  have hD : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  by_cases h3 : 3∣D
  · have h9 : D%9∈({0,3,4,5,6} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    obtain ⟨p,hp,hr,hd,_⟩ := multiplier_prime_mod_nine (by omega) hDx he h9
    have hp2 := hp.two_le
    have h5 : 5≤p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    exact ⟨p,hp,h5,hd,fun _ => hr⟩
  · obtain ⟨p,hp,h2,hd⟩ := witness_odd_multiplier_prime hDx he
    have hp3 : p≠3 := by rintro rfl; exact h3 hd
    have hp2 := hp.two_le
    have h5 : 5≤p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    exact ⟨p,hp,h5,hd,fun h => (h3 h).elim⟩

/-- Both signs on the square multiplier are excluded without any unit
classification as a hypothesis. -/
theorem witness_no_squared_point {D x y : ℕ} (hDx : D<x) (he : x^3+1=D*y^3)
    {u v : ℕ} (hu : 0<u) (hv : 0<v) : u^3+1≠D^2*v^3 ∧ u^3≠D^2*v^3+1 := by
  obtain ⟨p,hp,hodd,hpd⟩ := witness_odd_multiplier_prime hDx he
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  exact no_squared_multiplier_at_odd_prime hp hodd hpd (by omega) hy he hu hv

/-- The square-multiplier restriction holds on the exact unmodified
website target with no external hypothesis. -/
theorem target_iff_no_squared_point : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3∣D) ∧ x^3+1=D*y^3 ∧
      ∀ u v : ℕ, 0<u → 0<v → u^3+1≠D^2*v^3 ∧ u^3≠D^2*v^3+1 := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,fun _ _ hu hv => witness_no_squared_point hDx he hu hv⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

private theorem cubic_unit_coeff_dvd {D A B : ℤ} (hn : A^3+D*B^3=1) {b : ℕ} (hb : 0<b) :
    ∃ t : ℕ, 0<t ∧ (b:ℤ)∣(binomialPowerCoefficients D A B t).2.1 := by
  let : NeZero b := ⟨hb.ne'⟩
  let M := cubeMatrix D A B 0
  let φ := Int.castRingHom (ZMod b)
  have hdet : M.det=1 := by simpa [M,cubeMatrix_det] using hn
  have hunit : IsUnit (M.map φ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (φ.mapMatrix M).det
    rw [← RingHom.map_det, hdet,map_one]
    exact isUnit_one
  obtain ⟨U,hU⟩ := hunit
  let t := orderOf U
  have hpow : (M^t).map φ=1 := by
    rw [Matrix.map_pow,← hU,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]
    rfl
  have h1 := congrArg (fun T : Matrix (Fin 3) (Fin 3) (ZMod b) => T 1 0) hpow
  change φ ((M^t) 1 0)=0 at h1
  dsimp only [M] at h1
  rw [cubeMatrix_pow] at h1
  exact ⟨t,orderOf_pos U,(ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp h1⟩

private def companionChange (a b : ℤ) : CubeMatrix := !![b,0,0; 0,0,a*b; 0,1,0]

private theorem companion_change_power (a b z w k : ℤ) (n : ℕ) :
    companionChange a b*(cubeMatrix (a^2*b) z (b*k) w)^n=
      (cubeMatrix (a*b^2) z (a*w) k)^n*companionChange a b := by
  let P := companionChange a b
  let M := cubeMatrix (a^2*b) z (b*k) w
  let N := cubeMatrix (a*b^2) z (a*w) k
  have h : P*M=N*P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,M,N,companionChange,cubeMatrix,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
  change P*M^n=N^n*P
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,h,← mul_assoc]

private theorem opposite_cube_class_local {a b : ℕ} (hb : 0<b) {X Y E F z w k : ℤ}
    {p m n t : ℕ} (hp : p.Prime) (hodd : p≠2) (hpr : p∣a ∨ p∣b)
    (hX : ¬(p:ℤ)∣X) (hE : ¬(p:ℤ)∣E) (hY : Y≠0) (hF : F≠0)
    (hm : 0 < m) (hn : 0<n) (ht : 0<t)
    (hs : (cubeMatrix ((a:ℤ)^2*b) E F 0)^t=cubeMatrix ((a:ℤ)^2*b) z (b*k) w) :
    (cubeMatrix ((a:ℤ)*b^2) X Y 0)^m≠(cubeMatrix ((a:ℤ)*b^2) z (a*w) k)^n := by
  intro H
  let T := (cubeMatrix ((a:ℤ)*b^2) X Y 0)^m
  let S := (cubeMatrix ((a:ℤ)^2*b) E F 0)^(t*n)
  have hP : companionChange a b*S=T*companionChange a b := by
    dsimp only [S,T]
    rw [pow_mul,hs,H,companion_change_power]
  have h10 := congrArg (fun T : CubeMatrix => T 1 0) hP
  have h20 := congrArg (fun T : CubeMatrix => T 2 0) hP
  simp [Matrix.mul_apply,Fin.sum_univ_three,companionChange] at h10 h20
  have hL : T 1 0=(a:ℤ)*S 2 0 := by
    apply mul_left_cancel₀ (a:=(b:ℤ)) (by exact_mod_cast hb.ne')
    linear_combination -h10
  have hR : S 1 0=(b:ℤ)*T 2 0 := by linear_combination h20
  let e := (m*Y.natAbs).factorization p
  let f := ((t*n)*F.natAbs).factorization p
  have hpD : (p:ℤ)∣(a:ℤ)*b^2 := by
    rcases hpr with h|h
    · exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
    · exact dvd_mul_of_dvd_right ((show (p:ℤ)∣b by exact_mod_cast h).trans (dvd_pow_self _ (by decide : 2≠0))) _
  have hpE : (p:ℤ)∣(a:ℤ)^2*b := by
    rcases hpr with h|h
    · exact dvd_mul_of_dvd_left ((show (p:ℤ)∣a by exact_mod_cast h).trans (dvd_pow_self _ (by decide : 2≠0))) _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
  obtain ⟨TL,TQ⟩ := ramified_binomial_columns hp hodd hpD hX hY hm
  obtain ⟨SL,SQ⟩ := ramified_binomial_columns hp hodd hpE hE hF (Nat.mul_pos ht hn)
  change ¬(p:ℤ)^(e+1)∣T 1 0 at TL
  change (p:ℤ)^e∣T 2 0 at TQ
  change ¬(p:ℤ)^(f+1)∣S 1 0 at SL
  change (p:ℤ)^f∣S 2 0 at SQ
  rcases hpr with hpa|hpb
  · rcases le_or_gt e f with hef|hfe
    · apply TL
      rw [hL]
      have h := mul_dvd_mul (show (p:ℤ)∣a by exact_mod_cast hpa) SQ
      rw [← pow_succ' (p:ℤ) f] at h
      exact (pow_dvd_pow _ (by omega)).trans h
    · apply SL
      rw [hR]
      exact (pow_dvd_pow _ (show f+1≤e by omega)).trans (dvd_mul_of_dvd_right TQ _)
  · rcases le_or_gt f e with hfe|hef
    · apply SL
      rw [hR]
      have h := mul_dvd_mul (show (p:ℤ)∣b by exact_mod_cast hpb) TQ
      rw [← pow_succ' (p:ℤ) e] at h
      exact (pow_dvd_pow _ (by omega)).trans h
    · apply TL
      rw [hL]
      exact (pow_dvd_pow _ (show e+1≤f by omega)).trans (dvd_mul_of_dvd_right SQ _)


private theorem disjoint_cube_class_units {a b p : ℕ} (hb : 0<b) (hp : p.Prime)
    (hodd : p≠2) (hpr : p∣a ∨ p∣b) {r s : ℝ} (hr : 1<r)
    (hr3 : r^3=(a:ℝ)*b^2) (hs3 : s^3=(a:ℝ)^2*b) (hrs : r^2=(b:ℝ)*s) (hsr : s^2=(a:ℝ)*r)
    {X Y E F : ℤ} (hM : X^3+(a:ℤ)*b^2*Y^3=1) (hN : E^3+(a:ℤ)^2*b*F^3=1)
    (hY : Y≠0) (hF : F≠0) (hx : 0<(X:ℝ)+Y*r) (hx1 : (X:ℝ)+Y*r<1)
    (hf : 0<(E:ℝ)+F*s) (hf1 : (E:ℝ)+F*s<1) : False := by
  obtain ⟨t,ht,k,hk⟩ := cubic_unit_coeff_dvd hN hb
  let q := binomialPowerCoefficients ((a:ℤ)^2*b) E F t
  change q.2.1=(b:ℤ)*k at hk
  have hmat : (cubeMatrix ((a:ℤ)^2*b) E F 0)^t=cubeMatrix ((a:ℤ)^2*b) q.1 (b*k) q.2.2 := by
    rw [cubeMatrix_pow]
    change cubeMatrix _ q.1 q.2.1 q.2.2=_
    rw [hk]
  have hdet : (cubeMatrix ((a:ℤ)^2*b) E F 0).det=1 := by simpa [cubeMatrix_det] using hN
  have hdet' := congrArg Matrix.det hmat
  rw [Matrix.det_pow,hdet,one_pow,cubeMatrix_det] at hdet'
  have hq : (cubeMatrix (↑(a*b^2):ℤ) q.1 ((a:ℤ)*q.2.2) k).det=1 := by
    rw [cubeMatrix_det]
    push_cast
    linear_combination -hdet'
  have hval := binomialPowerCoefficients_eval (D:=((a:ℤ)^2*b)) (A:=E) (B:=F)
    (r:=s) (by push_cast; exact hs3) t
  change (q.1:ℝ)+q.2.1*s+q.2.2*s^2=((E:ℝ)+F*s)^t at hval
  rw [hk,Int.cast_mul,hsr] at hval
  have hv : cubeValue r q.1 ((a:ℤ)*q.2.2) k=((E:ℝ)+F*s)^t := by
    rw [←hval]
    dsimp [cubeValue]
    push_cast
    rw [hrs]
    ring
  have h0 : (cubeMatrix (↑(a*b^2):ℤ) X Y 0).det=1 := by simpa [cubeMatrix_det] using hM
  obtain ⟨m,n,hm,hn,H⟩ := common_cubic_unit_powers (D:=a*b^2) hr (by push_cast; exact hr3) h0 hq
    (by simpa [cubeValue] using hx) (by simpa [cubeValue] using hx1)
    (hv.symm ▸ pow_pos hf t) (hv.symm ▸ pow_lt_one₀ hf.le hf1 ht.ne')
  have avoid {z c d : ℤ} (hd : (p:ℤ)∣d) (hz : z^3+d*c=1) : ¬(p:ℤ)∣z := by
    intro h
    have h1 := dvd_add (h.trans (dvd_pow_self z (by decide : 3≠0))) (dvd_mul_of_dvd_left hd c)
    rw [hz] at h1
    exact hp.not_dvd_one (by exact_mod_cast h1)
  have hD : (p:ℤ)∣(a:ℤ)*b^2 := by
    rcases hpr with h|h
    · exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
    · exact dvd_mul_of_dvd_right ((show (p:ℤ)∣b by exact_mod_cast h).trans (dvd_pow_self _ (by decide : 2≠0))) _
  have hE : (p:ℤ)∣(a:ℤ)^2*b := by
    rcases hpr with h|h
    · exact dvd_mul_of_dvd_left ((show (p:ℤ)∣a by exact_mod_cast h).trans (dvd_pow_self _ (by decide : 2≠0))) _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
  push_cast at H
  exact opposite_cube_class_local hb hp hodd hpr (avoid hD hM) (avoid hE hN) hY hF hm hn ht hmat H

/-- A witness with multiplier a b² rules out both signs with multiplier a² b.
No squarefreeness or coprimality assumptions on a and b are needed. -/
theorem witness_excludes_companion_multiplier {a b x y : ℕ} (hDx : a*b^2<x)
    (he : x^3+1=(a*b^2)*y^3) {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    u^3+1≠(a^2*b)*v^3 ∧ u^3≠(a^2*b)*v^3+1 := by
  have hd : 0<a*b^2 := by by_contra! h; simp [show a*b^2=0 by omega] at he
  have ha : 0<a := by by_contra! h; simp [show a=0 by omega] at hd
  have hb : 0<b := by by_contra! h; simp [show b=0 by omega] at hd
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  obtain ⟨p,hp,hodd,hpd⟩ := witness_odd_multiplier_prime hDx he
  have hpr : p∣a ∨ p∣b := (hp.dvd_mul.mp hpd).imp_right hp.dvd_of_dvd_pow
  have hd1 : 1<a*b^2 := hp.one_lt.trans_le (Nat.le_of_dvd hd hpd)
  let r := ((a*b^2:ℕ):ℝ)^((3:ℝ)⁻¹)
  let s := r^2/(b:ℝ)
  have hdc : 0<((a*b^2:ℕ):ℝ) := by exact_mod_cast hd
  have hr0 : 0<r := Real.rpow_pos_of_pos hdc _
  have hrD : r^3=((a*b^2:ℕ):ℝ) := Real.rpow_inv_natCast_pow hdc.le (by decide)
  have hr : 1<r := lt_of_pow_lt_pow_left₀ 3 hr0.le (by rw [hrD,one_pow]; exact_mod_cast hd1)
  have hr3 : r^3=(a:ℝ)*b^2 := by simpa using hrD
  have hbR : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hs : 0<s := by dsimp [s]; positivity
  have hrs : r^2=(b:ℝ)*s := by dsimp [s]; field_simp
  have hsr : s^2=(a:ℝ)*r := by dsimp [s]; field_simp; linear_combination hr3
  have hs3 : s^3=(a:ℝ)^2*b := by
    calc _ = (r^3)^2/(b:ℝ)^3 := by dsimp [s]; ring
         _ = _ := by rw [hr3]; field_simp
  have heZ : (x:ℤ)^3+1=(a:ℤ)*b^2*y^3 := by exact_mod_cast he
  have heR : (x:ℝ)^3+1=(a:ℝ)*b^2*y^3 := by exact_mod_cast he
  obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (by exact_mod_cast (show 0<x by omega) : 0<(x:ℝ))
    (by positivity : 0<(y:ℝ)*r) (by rw [mul_pow,hr3,heR]; ring)
  have impossible {E F : ℤ} (hF : F≠0) (hN : E^3+(a:ℤ)^2*b*F^3=1)
      (hf : 0<(E:ℝ)+F*s) (hf1 : (E:ℝ)+F*s<1) : False := by
    apply disjoint_cube_class_units hb hp hodd hpr hr hr3 hs3 hrs hsr (X:= -(x:ℤ)) (Y:=(y:ℤ))
      (by linear_combination -heZ) hN (by exact_mod_cast hy.ne') hF _ _ hf hf1
    · push_cast; linarith only [h0]
    · push_cast; linarith only [h1]
  have hvs : ((v:ℝ)*s)^3=(a:ℝ)^2*b*v^3 := by rw [mul_pow,hs3]; ring
  constructor
  · intro h
    have hR : (u:ℝ)^3+1=(a:ℝ)^2*b*v^3 := by exact_mod_cast h
    have hZ : (u:ℤ)^3+1=(a:ℤ)^2*b*v^3 := by exact_mod_cast h
    obtain ⟨hl,hh,_⟩ := direct_binomial_unit_size (by exact_mod_cast hu : 0<(u:ℝ)) (by positivity) (hvs.trans hR.symm)
    apply impossible (E:= -(u:ℤ)) (F:=(v:ℤ)) (by exact_mod_cast hv.ne') (by linear_combination -hZ)
    · push_cast; linarith only [hl]
    · push_cast; linarith only [hh]
  · intro h
    have hR : (u:ℝ)^3=(a:ℝ)^2*b*v^3+1 := by exact_mod_cast h
    have hZ : (u:ℤ)^3=(a:ℤ)^2*b*v^3+1 := by exact_mod_cast h
    obtain ⟨hl,hh,_⟩ := direct_binomial_unit_size (by positivity : 0<(v:ℝ)*s) (by exact_mod_cast hu : 0<(u:ℝ))
      (by rw [hvs,hR])
    apply impossible (E:=(u:ℤ)) (F:= -(v:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hv.ne')) (by linear_combination hZ)
    · push_cast; linarith only [hl]
    · push_cast; linarith only [hh]

/-- The point (4n+3,1) on the companion equation excludes an entire
family of multipliers. At n=0 the multiplier is 98 and its companion is 28. -/
theorem no_multiplier_from_three_mod_four (n x y : ℕ) :
    let b := 16*n^3+36*n^2+27*n+7
    ¬(2*b^2<x ∧ x^3+1=2*b^2*y^3) := by
  dsimp only
  rintro ⟨hx,he⟩
  apply (witness_excludes_companion_multiplier hx he (u:=4*n+3) (v:=1) (by omega) (by decide)).1
  ring

/-- Exact site statement with the restrictions from every factorization D=a b². -/
theorem target_iff_no_companion_point : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3∣D) ∧ x^3+1=D*y^3 ∧
      ∀ a b : ℕ, D=a*b^2 → ∀ u v : ℕ, 0<u → 0<v →
        u^3+1≠(a^2*b)*v^3 ∧ u^3≠(a^2*b)*v^3+1 := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,by rintro a b rfl u v hu hv; exact witness_excludes_companion_multiplier hDx he hu hv⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

private theorem binomial_ramified_slope {D A B : ℤ} {p n : ℕ} (hp : p.Prime) (hp7 : 7≤p)
    (hD : (p:ℤ)∣D) (hA : ¬(p:ℤ)∣A) (hB : B≠0) (hn : 0<n) (hpn : p∣n) :
    let M := (cubeMatrix D A B 0)^n
    ∃ e : ℕ, (¬(p:ℤ)^(e+1)∣M 1 0) ∧ (p:ℤ)^(e+1)∣B*M 1 0+2*A*M 2 0 := by
  let e := (n*B.natAbs).factorization p
  let M := (cubeMatrix D A B 0)^n
  let f (k : ℕ) : ℤ := (n.choose k:ℤ)*A^(n-k)*B^k*D^(k/3)
  have hn2 := (Nat.le_of_dvd hn hpn)
  have fact (k : ℕ) (hk : 3≤k) (hrem : k%3=1 ∨ k%3=2) : k.factorization p+1≤k/3 := by
    have small (i : ℕ) : 3*(i+1)+2<7^(i+1) := by
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ 7 (i+1)]; omega
    have h := small (k/3-1)
    rw [show k/3-1+1=k/3 by omega] at h
    have hlt : k<p^(k/3) := (show k<7^(k/3) by omega).trans_le (Nat.pow_le_pow_left hp7 _)
    by_contra! hfac
    exact hlt.not_ge (Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization (by omega : k≠0)).mpr (by omega)))
  have approx (l : Fin 3) (hl : l=1 ∨ l=2) : (p:ℤ)^(e+1)∣M l 0-f l.val := by
    let g (k : ℕ) := if k%3=l.val then f k else 0
    have he : M l 0=∑ k ∈ Finset.range (n+1), g k := by
      rw [show M=(cubeMatrix D A B 0)^n from rfl,binomial_expansion_entry]
      apply Finset.sum_congr rfl
      intro k hk
      rw [cube_root_power_entry]
      by_cases h : k%3=l.val <;> simp [h,g,f]
    have hl12 : l.val=1 ∨ l.val=2 := hl.elim (fun h => h ▸ Or.inl rfl) (fun h => h ▸ Or.inr rfl)
    have hle : l.val∈Finset.range (n+1) := by simp; omega
    have hgl : g l.val=f l.val := by simp [g,Nat.mod_eq_of_lt l.isLt]
    rw [he,← Finset.sum_erase_add _ g hle,hgl,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hh,hk⟩ := Finset.mem_erase.mp hk
    by_cases hr : k%3=l.val
    · simp only [g,if_pos hr]
      exact ramified_binomial_term hp hD hB (by omega) (by simpa using hk) (fact k (by omega) (by omega))
    · simp [g,hr]
  have hL := approx 1 (Or.inl rfl)
  have hQ := approx 2 (Or.inr rfl)
  change (p:ℤ)^(e+1)∣M 1 0-f 1 at hL
  change (p:ℤ)^(e+1)∣M 2 0-f 2 at hQ
  have hcN : n.choose 2*2=n*(n-1) := by simpa using (Nat.choose_mul (n:=n) (k:=2) (s:=1) (by decide))
  have hc := congrArg (fun t : ℕ => (t:ℤ)) hcN
  push_cast [Nat.cast_sub (show 1≤n by omega)] at hc
  have hmain : B*f 1+2*A*f 2=(n:ℤ)*B*n*(A^(n-2)*A*B) := by
    simp only [f,Nat.choose_one_right,pow_one,show 1/3=0 by decide,pow_zero,mul_one]
    rw [show n-1=n-2+1 by omega,pow_succ]
    linear_combination (A^(n-2)*A*B^2)*hc
  have hd : (p:ℤ)^e∣(n:ℤ)*B := by
    apply Int.natAbs_dvd_natAbs.mp
    simp only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul]
    exact (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn.ne' (Int.natAbs_ne_zero.mpr hB))).mpr le_rfl
  have hM := dvd_mul_of_dvd_left (mul_dvd_mul hd (show (p:ℤ)∣n by exact_mod_cast hpn)) (A^(n-2)*A*B)
  rw [←pow_succ,←hmain] at hM
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_right hL B) (dvd_mul_of_dvd_right hQ (2*A))) hM
  refine ⟨e,(ramified_binomial_columns hp (by omega) hD hA hB hn).1,?_⟩
  change (p:ℤ)^(e+1)∣B*M 1 0+2*A*M 2 0
  rw [show B*M 1 0+2*A*M 2 0 = B*(M 1 0-f 1)+(2*A)*(M 2 0-f 2)+(B*f 1+2*A*f 2) by ring]
  exact h

private theorem equal_projective_slopes {p : ℕ} (hp : p.Prime) {L Q a b c d : ℤ} {e f : ℕ}
    (hL : ¬(p:ℤ)^(e+1)∣L) (hL' : ¬(p:ℤ)^(f+1)∣L)
    (h1 : (p:ℤ)^(e+1)∣a*L+b*Q) (h2 : (p:ℤ)^(f+1)∣c*L+d*Q) : (p:ℤ)∣d*a-b*c := by
  let j := min e f
  have h0 : ¬(p:ℤ)^(j+1)∣L := by rcases le_total e f with h|h <;> simp [j,h,hL,hL']
  have ha := (pow_dvd_pow (p:ℤ) (show j+1≤e+1 by dsimp [j]; omega)).trans h1
  have hb := (pow_dvd_pow (p:ℤ) (show j+1≤f+1 by dsimp [j]; omega)).trans h2
  have hc : (p:ℤ)^(j+1)∣(d*a-b*c)*L := by
    rw [show (d*a-b*c)*L = d*(a*L+b*Q)-b*(c*L+d*Q) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right ha d) (dvd_mul_of_dvd_right hb b)
  by_contra hnd
  have cop := (hp.coprime_iff_not_dvd.mpr (show ¬p∣(d*a-b*c).natAbs by simpa using Int.natAbs_dvd_natAbs.not.mpr hnd)).pow_left (j+1)
  apply h0
  apply Int.natAbs_dvd_natAbs.mp
  have HH := Int.natAbs_dvd_natAbs.mpr hc
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at HH ⊢
  exact cop.dvd_of_dvd_mul_left HH

private theorem quotient_ramified_slope {D G A B h : ℤ} {p n : ℕ} (hp : p.Prime) (hp3 : 3≤p)
    (hG : ¬(p:ℤ)∣G) (hA : ¬(p:ℤ)∣A) (hh : (p:ℤ)∣h) (hh0 : h≠0) (hn : 0<n) :
    let R := (cubeMatrix D G (h*A) (-h*B))^n
    ∃ e : ℕ, (¬(p:ℤ)^(e+1)∣R 1 0) ∧ (p:ℤ)^(e+1)∣B*R 1 0+A*R 2 0 := by
  let R := cubeMatrix D G (h*A) (-h*B)
  let V := cubeMatrix D 0 A (-B)
  let e := (n*h.natAbs).factorization p
  have repr : R=h • V+G • (1:CubeMatrix) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [R,V,cubeMatrix] <;> ring
  have approx (l : Fin 3) (hl : l≠0) :
      (p:ℤ)^(e+1)∣(R^n) l 0-(n:ℤ)*G^(n-1)*h*V l 0 := by
    let f (k : ℕ) := (n.choose k:ℤ)*G^(n-k)*h^k*(V^k) l 0
    have he : (R^n) l 0=∑ k ∈ Finset.range (n+1), f k := by
      rw [repr,(((Commute.one_right V).smul_left h).smul_right G).add_pow,Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show (↑(n.choose k):CubeMatrix)=(n.choose k:ℤ) • (1:CubeMatrix) by simp]
      simp only [_root_.smul_pow,one_pow,Matrix.mul_smul,mul_one,Matrix.smul_apply,smul_eq_mul,f]
      ring
    have h1 : f 1=(n:ℤ)*G^(n-1)*h*V l 0 := by simp [f]
    rw [he,←Finset.sum_erase_add _ f (show 1∈Finset.range (n+1) by simpa using hn),←h1,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hk1,hk⟩ := Finset.mem_erase.mp hk
    by_cases hk0 : k=0
    · simp [hk0,f,hl]
    have ht (j : ℕ) : j+2<3^(j+1) := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ 3 (j+1)]; omega
    have hlt : k<p^(k-1) := by
      have H := ht (k-2)
      rw [show k-2+1=k-1 by omega,show k-2+2=k by omega] at H
      exact H.trans_le (Nat.pow_le_pow_left hp3 _)
    have hord : k.factorization p+1≤k-1 := by
      by_contra! h
      exact hlt.not_ge (Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization hk0).mpr (by omega)))
    have hd := ramified_choose_term (n:=n) hp hh hh0 (show 0<k by omega) (by simpa using hk) hord
    obtain ⟨z,hz⟩ := hd
    refine ⟨z*G^(n-k)*(V^k) l 0,?_⟩
    dsimp only [f,e]
    rw [show h^k=h*h^(k-1) by rw [←pow_succ']; congr 1; omega]
    linear_combination G^(n-k)*(V^k) l 0*hz
  have hl := approx 1 (by decide)
  have hq := approx 2 (by decide)
  change (p:ℤ)^(e+1)∣(R^n) 1 0-(n:ℤ)*G^(n-1)*h*A at hl
  change (p:ℤ)^(e+1)∣(R^n) 2 0-(n:ℤ)*G^(n-1)*h*(-B) at hq
  refine ⟨e,?_,?_⟩
  · intro hbad
    have hmain := dvd_sub hbad hl
    rw [sub_sub_cancel] at hmain
    have hd : (p:ℤ)^(e+1)∣((n:ℤ)*h)*(G^(n-1)*A) := by
      rw [show ((n:ℤ)*h)*(G^(n-1)*A)=(n:ℤ)*G^(n-1)*h*A by ring]
      exact hmain
    have hnat := Int.natAbs_dvd_natAbs.mpr hd
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hnat
    have copG := (hp.coprime_iff_not_dvd.mpr (show ¬p∣G.natAbs by simpa using Int.natAbs_dvd_natAbs.not.mpr hG)).pow_right (n-1)
    have copA := hp.coprime_iff_not_dvd.mpr (show ¬p∣A.natAbs by simpa using Int.natAbs_dvd_natAbs.not.mpr hA)
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn.ne' (Int.natAbs_ne_zero.mpr hh0))).mp
      (((copG.mul_right copA).pow_left (e+1)).dvd_of_dvd_mul_right hnat)
    dsimp only [e] at hv
    omega
  · change (p:ℤ)^(e+1)∣B*(R^n) 1 0+A*(R^n) 2 0
    rw [show B*(R^n) 1 0+A*(R^n) 2 0=B*((R^n) 1 0-(n:ℤ)*G^(n-1)*h*A)+A*((R^n) 2 0-(n:ℤ)*G^(n-1)*h*(-B)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hl B) (dvd_mul_of_dvd_right hq A)

private theorem ordered_binomial_power_slopes {D A B E F : ℤ} {p m n : ℕ} (hp : p.Prime)
    (hp7 : 7≤p) (hpD : (p:ℤ)∣D) (hA : ¬(p:ℤ)∣A) (hE : ¬(p:ℤ)∣E)
    (hB : B≠0) (hF : F≠0) (hprim : ¬((p:ℤ)∣B ∧ (p:ℤ)∣F))
    (hM : A^3+D*B^3=1) (hn : 0<n) (hnm : n ≤ m) (hpm : p∣m) (hpn : p∣n)
    (H : (cubeMatrix D A B 0)^m=(cubeMatrix D E F 0)^n) : A*F=E*B := by
  let M := cubeMatrix D A B 0
  let N := cubeMatrix D E F 0
  let h := A*F-E*B
  let G := E*A^2+D*F*B^2
  let R := cubeMatrix D G (h*A) (-h*B)
  have HP := Nat.prime_iff_prime_int.mp hp
  change M^m=N^n at H
  obtain ⟨i,hLi,hSi⟩ := binomial_ramified_slope hp hp7 hpD hA hB (by omega : 0 < m) hpm
  obtain ⟨j,hLj,hSj⟩ := binomial_ramified_slope hp hp7 hpD hE hF hn hpn
  change ¬(p:ℤ)^(i+1)∣(M^m) 1 0 at hLi
  change (p:ℤ)^(i+1)∣B*(M^m) 1 0+2*A*(M^m) 2 0 at hSi
  change ¬(p:ℤ)^(j+1)∣(N^n) 1 0 at hLj
  change (p:ℤ)^(j+1)∣F*(N^n) 1 0+2*E*(N^n) 2 0 at hSj
  rw [←H] at hLj hSj
  have hp2 : ¬(p:ℤ)∣2 := by
    intro hz
    have := Nat.le_of_dvd (by decide : 0<2) (show p∣2 by exact_mod_cast hz)
    omega
  have hrel := equal_projective_slopes hp hLi hLj hSi hSj
  have hh : (p:ℤ)∣h := by
    have hz : (p:ℤ)∣ -(2*h) := by
      rw [show -(2*h)=2*E*B-2*A*F by dsimp [h]; ring]
      exact hrel
    exact (HP.dvd_mul.mp (dvd_neg.mp hz)).resolve_left hp2
  by_contra hne
  have hh0 : h≠0 := sub_ne_zero.mpr hne
  have hG : ¬(p:ℤ)∣G := by
    intro hd
    have hz := dvd_sub hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpD F) (B^2))
    change (p:ℤ)∣E*A^2+D*F*B^2-D*F*B^2 at hz
    rw [add_sub_cancel_right] at hz
    exact hA (HP.dvd_of_dvd_pow ((HP.dvd_mul.mp hz).resolve_left hE))
  have hrm : R*M=N := by
    dsimp only [R,M,N,G,h]
    rw [cubeMatrix_mul]
    congr 1
    · linear_combination E*hM
    · linear_combination F*hM
    · ring
  have hcomm : Commute R M := by
    change R*M=M*R
    dsimp only [R,M]
    rw [cubeMatrix_mul,cubeMatrix_mul]
    congr 1 <;> ring
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [M,cubeMatrix_det,hM])
  have hRn : R^n=M^(m-n) := by
    apply (hu.pow n).mul_right_cancel
    rw [←hcomm.mul_pow,hrm,←pow_add,Nat.sub_add_cancel hnm,H]
  obtain ⟨f,hLf,hSf⟩ := quotient_ramified_slope (D:=D) (B:=B) hp (by omega) hG hA hh hh0 hn
  change ¬(p:ℤ)^(f+1)∣(R^n) 1 0 at hLf
  change (p:ℤ)^(f+1)∣B*(R^n) 1 0+A*(R^n) 2 0 at hSf
  rw [hRn] at hLf hSf
  by_cases hz : m-n=0
  · rw [hz,pow_zero] at hLf
    exact hLf (by simp)
  obtain ⟨g,hLg,hSg⟩ := binomial_ramified_slope hp hp7 hpD hA hB (Nat.pos_of_ne_zero hz) (Nat.dvd_sub hpm hpn)
  have hc := equal_projective_slopes hp hLg hLf hSg hSf
  have hAB : (p:ℤ)∣A*B := by
    apply dvd_neg.mp
    rw [show -(A*B)=A*B-2*A*B by ring]
    exact hc
  have hb := (HP.dvd_mul.mp hAB).resolve_left hA
  have haf : (p:ℤ)∣A*F := by
    rw [show A*F=h+E*B by dsimp [h]; ring]
    exact dvd_add hh (dvd_mul_of_dvd_right hb E)
  exact hprim ⟨hb,(HP.dvd_mul.mp haf).resolve_left hA⟩

private theorem binomial_unit_interval {D : ℕ} {r : ℝ} (hr : 1<r) (hr3 : r^3=(D:ℝ))
    {A B : ℤ} (hB : B≠0) (he : A^3+(D:ℤ)*B^3=1) :
    0<(A:ℝ)+B*r ∧ (A:ℝ)+B*r<1 := by
  have ha : (A:ℝ)^3+((B:ℝ)*r)^3=1 := by
    rw [mul_pow,hr3,mul_comm ((B:ℝ)^3)]
    exact_mod_cast he
  rcases lt_or_gt_of_ne hB with hb|hb
  · have hbr : (B:ℝ)*r<0 := mul_neg_of_neg_of_pos (by exact_mod_cast hb) (by linarith)
    have hA : 0<(A:ℝ) := (Odd.pow_pos_iff (by decide : Odd 3)).mp (by linarith only [ha,(Odd.pow_neg (by decide : Odd 3) hbr)])
    obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (neg_pos.mpr hbr) hA (by linear_combination ha)
    constructor <;> linarith only [h0,h1]
  · have hb1 : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by omega)
    have hg : 1<(B:ℝ)*r := hr.trans_le (le_mul_of_one_le_left (by linarith) hb1)
    have hA : (A:ℝ)<0 := (Odd.pow_neg_iff (by decide : Odd 3)).mp (by linarith only [ha,one_lt_pow₀ hg (by decide : 3≠0)])
    obtain ⟨h0,h1,_⟩ := direct_binomial_unit_size (neg_pos.mpr hA) (by linarith : 0<(B:ℝ)*r) (by linear_combination ha)
    constructor <;> linarith only [h0,h1]

/-- A prime p≥7 dividing D forces uniqueness of the nontrivial integral
point of A³+D B³=1, including signs and arbitrary common factors in the
two candidate denominators. -/
theorem binomial_thue_unique_at_large_prime {D p : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hpD : p∣D)
    {A B E F : ℤ} (hB : B≠0) (hF : F≠0) (hM : A^3+(D:ℤ)*B^3=1) (hN : E^3+(D:ℤ)*F^3=1)
    (hD0 : 0<D) : A=E ∧ B=F := by
  let g := Nat.gcd B.natAbs F.natAbs
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hB)
  have hb : (g:ℤ)∣B := by apply Int.natAbs_dvd_natAbs.mp; simpa [g] using Nat.gcd_dvd_left B.natAbs F.natAbs
  have hf : (g:ℤ)∣F := by apply Int.natAbs_dvd_natAbs.mp; simpa [g] using Nat.gcd_dvd_right B.natAbs F.natAbs
  obtain ⟨b,hb⟩ := hb
  obtain ⟨f,hf⟩ := hf
  have hb0 : b≠0 := by rintro rfl; simp [hb] at hB
  have hf0 : f≠0 := by rintro rfl; simp [hf] at hF
  have prim : ¬((p:ℤ)∣b ∧ (p:ℤ)∣f) := by
    rintro ⟨hpb,hpf⟩
    have hb' : g*p∣B.natAbs := by simpa only [←hb,Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mul_dvd_mul (dvd_refl (g:ℤ)) hpb)
    have hf' : g*p∣F.natAbs := by simpa only [←hf,Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mul_dvd_mul (dvd_refl (g:ℤ)) hpf)
    have := Nat.le_of_dvd hg (Nat.dvd_gcd hb' hf')
    have := Nat.mul_lt_mul_of_pos_left hp.one_lt hg
    omega
  let d := D*g^3
  have hpd : p∣d := dvd_mul_of_dvd_left hpD _
  have hd : 0<d := Nat.mul_pos hD0 (pow_pos hg _)
  have hd1 := hp.one_lt.trans_le (Nat.le_of_dvd hd hpd)
  have hm : A^3+(d:ℤ)*b^3=1 := by dsimp only [d]; push_cast; rw [hb] at hM; linear_combination hM
  have hn : E^3+(d:ℤ)*f^3=1 := by dsimp only [d]; push_cast; rw [hf] at hN; linear_combination hN
  let r := (d:ℝ)^((3:ℝ)⁻¹)
  have hr0 : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have hr3 : r^3=(d:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hr : 1<r := lt_of_pow_lt_pow_left₀ 3 hr0.le (by rw [hr3,one_pow]; exact_mod_cast hd1)
  have hpdZ : (p:ℤ)∣d := by exact_mod_cast hpd
  have avoid {z c : ℤ} (h : z^3+(d:ℤ)*c^3=1) : ¬(p:ℤ)∣z := by
    intro hz
    have h1 := dvd_add (hz.trans (dvd_pow_self z (by decide : 3≠0))) (dvd_mul_of_dvd_left hpdZ (c^3))
    rw [h] at h1
    exact hp.not_dvd_one (by exact_mod_cast h1)
  have ⟨h0,h1⟩ := binomial_unit_interval hr hr3 hb0 hm
  have ⟨h0',h1'⟩ := binomial_unit_interval hr hr3 hf0 hn
  obtain ⟨i,j,hi,hj,H⟩ := common_cubic_unit_powers hr hr3
    (show (cubeMatrix d A b 0).det=1 by simpa [cubeMatrix_det] using hm)
    (show (cubeMatrix d E f 0).det=1 by simpa [cubeMatrix_det] using hn)
    (by simpa [cubeValue] using h0) (by simpa [cubeValue] using h1)
    (by simpa [cubeValue] using h0') (by simpa [cubeValue] using h1')
  have HH := congrArg (fun T : CubeMatrix => T^p) H
  simp only [←pow_mul] at HH
  have hsl : A*f=E*b := by
    rcases le_total j i with h|h
    · exact ordered_binomial_power_slopes hp hp7 hpdZ (avoid hm) (avoid hn) hb0 hf0 prim hm
        (Nat.mul_pos hj hp.pos) (Nat.mul_le_mul_right p h) (dvd_mul_left _ _) (dvd_mul_left _ _) HH
    · exact (ordered_binomial_power_slopes hp hp7 hpdZ (avoid hn) (avoid hm) hf0 hb0 (fun z => prim z.symm) hn
        (Nat.mul_pos hi hp.pos) (Nat.mul_le_mul_right p h) (dvd_mul_left _ _) (dvd_mul_left _ _) HH.symm).symm
  have hc : f^3=b^3 := calc
    f^3 = (A*f)^3+(d:ℤ)*b^3*f^3 := by linear_combination -f^3*hm
    _ = (E*b)^3+(d:ℤ)*b^3*f^3 := by rw [hsl]
    _ = b^3 := by linear_combination b^3*hn
  have heq : f=b := (Odd.pow_inj (by decide : Odd 3)).mp hc
  rw [heq] at hsl hf
  exact ⟨mul_right_cancel₀ hb0 hsl,hb.trans hf.symm⟩

private def small_order_unit (D : ℕ) : CubeMatrix :=
  if D=5 then cubeMatrix 5 1 (-4) 2 else cubeMatrix 10 1 6 (-3)

private theorem small_order_value {D : ℕ} {r : ℝ} (hD : D=5 ∨ D=10) (hr3 : r^3=(D:ℝ)) (hr : 0<r) :
    let t := if D=5 then 1-4*r+2*r^2 else 1+6*r-3*r^2
    (1/600:ℝ)<t ∧ t<1 ∧ (17/10:ℝ)<r := by
  have bounds (l h : ℝ) (hl : 0≤l) (hh : 0≤h) (h1 : l^3<(D:ℝ)) (h2 : (D:ℝ)<h^3) :
      l<r ∧ r<h ∧ l^2<r^2 ∧ r^2<h^2 := by
    have hlo := lt_of_pow_lt_pow_left₀ 3 hr.le (hr3 ▸ h1 : l^3<r^3)
    have hhi := lt_of_pow_lt_pow_left₀ 3 hh (hr3 ▸ h2 : r^3<h^3)
    exact ⟨hlo,hhi,pow_lt_pow_left₀ hlo hl (by decide),pow_lt_pow_left₀ hhi hr.le (by decide)⟩
  rcases hD with rfl|rfl
  · have ⟨hl,hh,hl2,hh2⟩ := bounds (170997/100000) (170998/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hl hh hl2 hh2 ⊢
    constructor <;> first | linarith | constructor <;> linarith
  · have ⟨hl,hh,hl2,hh2⟩ := bounds (215443/100000) (215444/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hl hh hl2 hh2 ⊢
    constructor <;> first | linarith | constructor <;> linarith

set_option maxRecDepth 20000 in
private theorem small_order_slice {D : ℕ} (hD : D=5 ∨ D=10) {r : ℝ} (hr3 : r^3=(D:ℝ)) (hr0 : 0<r)
    {a b c : ℤ} (hn : (cubeMatrix D a b c).det=1)
    (hl : (if D=5 then 1-4*r+2*r^2 else 1+6*r-3*r^2)<cubeValue r a b c) (hh : cubeValue r a b c≤1) :
    a=1 ∧ b=0 ∧ c=0 := by
  obtain ⟨hu,_,hr⟩ := small_order_value hD hr3 hr0
  let t := cubeValue r a b c
  let S := (a:ℝ)^2+((b:ℝ)*r)^2+((c:ℝ)*r^2)^2
  have ht : (1/600:ℝ)<t := hu.trans hl
  have ht0 : 0<t := by linarith
  have hID : 3*t*S=t^3+2 := cubic_coordinate_size_identity hr3 ((cubeMatrix_det _ _ _ _).symm.trans hn)
  have hS' : S<401 := by
    by_contra! h
    have hh2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht0.le hh 2
    have h3 : t^3≤t := by rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right hh2 ht0.le
    have H := mul_le_mul_of_nonneg_left h ht0.le
    nlinarith only [H,hID,ht,h3]
  have bound (z : ℤ) (s : ℝ) (L : ℕ) (hs : 0<s) (hmag : 401≤((L:ℝ)*s)^2) (hz : ((z:ℝ)*s)^2<401) :
      -(L:ℤ)<z ∧ z<(L:ℤ) := by
    have hab : |(z:ℝ)|<(L:ℝ) := by
      by_contra! h
      have H := pow_le_pow_left₀ (show (0:ℝ)≤(L:ℝ)*s by positivity) (mul_le_mul_of_nonneg_right h hs.le) 2
      simp only [mul_pow,sq_abs] at H hz hmag
      linarith only [H,hmag,hz]
    exact_mod_cast abs_lt.mp hab
  have haz := bound a 1 21 (by norm_num) (by norm_num) (by dsimp [S] at hS'; simp only [mul_one]; nlinarith only [hS',sq_nonneg ((b:ℝ)*r),sq_nonneg ((c:ℝ)*r^2)])
  have hbz := bound b r 12 hr0 (by norm_num; nlinarith only [hr,sq_nonneg (r-17/10)])
    (by dsimp [S] at hS'; nlinarith only [hS',sq_nonneg (a:ℝ),sq_nonneg ((c:ℝ)*r^2)])
  have hr2 : (17/10:ℝ)^2<r^2 := pow_lt_pow_left₀ hr (by norm_num) (by decide)
  have hcz := bound c (r^2) 8 (sq_pos_of_pos hr0) (by norm_num; nlinarith only [hr2,sq_nonneg (r^2-(17/10)^2)])
    (by dsimp [S] at hS'; nlinarith only [hS',sq_nonneg (a:ℝ),sq_nonneg ((b:ℝ)*r)])
  have table : ∀ d∈({5,10}:Finset ℕ), ∀ A∈Finset.Icc (-20:ℤ) 20, ∀ B∈Finset.Icc (-11:ℤ) 11, ∀ C∈Finset.Icc (-7:ℤ) 7,
      A^3+(d:ℤ)*B^3+(d:ℤ)^2*C^3-3*d*A*B*C=1 →
      (A=1 ∧ B=0 ∧ C=0) ∨ (d=5 ∧ A=1 ∧ B= -4 ∧ C=2) ∨ (d=10 ∧ A=1 ∧ B=6 ∧ C= -3) := by decide
  have H := table D (by simpa using hD) a (Finset.mem_Icc.mpr (by omega)) b (Finset.mem_Icc.mpr (by omega)) c (Finset.mem_Icc.mpr (by omega))
    ((cubeMatrix_det _ _ _ _).symm.trans hn)
  rcases H with h|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact h
  · norm_num [cubeValue] at hl
  · norm_num [cubeValue] at hl


private theorem ten_unit_entry {n : ℕ} (hn : 0<n) (l : Fin 3) (hl : l=1 ∨ l=2) :
    ((small_order_unit 10)^n) l 0≠0 := by
  let V := cubeMatrix 10 0 2 (-1)
  have he : small_order_unit 10=(3:ℤ) • V+1 := by decide
  have hd := three_lift_entry (1:CubeMatrix) V l hn
  simp only [one_mul,←he] at hd
  intro hz
  rw [hz,show (1:CubeMatrix) l 0=0 by rcases hl with rfl|rfl <;> decide] at hd
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  have h3 : 3^((n.factorization 3)+2)∣3*n := by
    rcases hl with rfl|rfl
    · change 3^(n.factorization 3+2)∣(0-0-3*(n:ℤ)*2).natAbs at ha
      simp only [sub_zero,zero_sub,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at ha
      exact ((show Nat.Coprime 3 2 by decide).pow_left (n.factorization 3+2)).dvd_of_dvd_mul_right ha
    · change 3^(n.factorization 3+2)∣(0-0-3*(n:ℤ)*(-1)).natAbs at ha
      simpa [Int.natAbs_mul] using ha
  have H := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.ne')).mp h3
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,Nat.prime_three.factorization_self] at H
  omega

private theorem five_unit_linear {n : ℕ} (hn : 0<n) : ((small_order_unit 5)^n) 1 0≠0 := by
  let U := small_order_unit 5
  have hres (m : ℕ) : ((U^m) 0 0)%5=1 ∧ ((U^m) 1 0)%5=(m:ℤ)%5 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ']
      simp only [Matrix.mul_apply,Fin.sum_univ_three,Nat.cast_succ]
      change (1*(U^m) 0 0+10*(U^m) 1 0+(-20)*(U^m) 2 0)%5=1 ∧
        ((-4)*(U^m) 0 0+1*(U^m) 1 0+10*(U^m) 2 0)%5=((m:ℤ)+1)%5
      omega
  intro hz
  change (U^n) 1 0=0 at hz
  have h := (hres n).2
  rw [hz] at h
  have h5 : 5∣n := by
    apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_of_emod_eq_zero (by simpa using h.symm)
  obtain ⟨m,hm⟩ := h5
  have he : U^5=cubeMatrix 5 70001 (5*(-12924)) (-(5:ℤ)*(-2770)) := by decide
  obtain ⟨e,hne,_⟩ := quotient_ramified_slope (D:=5) (p:=5) (B:= -2770) (G:=70001) (A:= -12924) (h:=5)
    (by decide) (by decide) (by decide) (by decide) dvd_rfl (by decide) (show 0 < m by omega)
  rw [hm,pow_mul,he] at hz
  exact hne (by rw [hz]; exact dvd_zero _)

private theorem no_small_order_binomial {D x y : ℕ} (hD : D=10 ∨ D=25 ∨ D=100) :
    x^3+1≠D*y^3 := by
  intro he
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  have hx : 0<x := by
    by_contra! h
    have hle := Nat.le_of_dvd (by decide : 0<1) (show D∣1 by exact ⟨y^3,by simpa [show x=0 by omega] using he⟩)
    omega
  have classify {d : ℕ} (hd : d=5 ∨ d=10) {b c : ℤ} {r : ℝ} (hr : 0<r) (hr3 : r^3=(d:ℝ))
      (hM : (cubeMatrix d (-(x:ℤ)) b c).det=1)
      (h0 : 0<cubeValue r (-(x:ℤ)) b c) (h1 : cubeValue r (-(x:ℤ)) b c<1) :
      ∃ n : ℕ, 0<n ∧ cubeMatrix d (-(x:ℤ)) b c=(small_order_unit d)^n := by
    obtain ⟨hl,hh,_⟩ := small_order_value hd hr3 hr
    have gen {a i j : ℤ} (hu : small_order_unit d=cubeMatrix d a i j)
        (hv : cubeValue r a i j=(if d=5 then 1-4*r+2*r^2 else 1+6*r-3*r^2))
        (hN : (cubeMatrix d a i j).det=1) :
        ∃ n : ℕ, 0<n ∧ cubeMatrix d (-(x:ℤ)) b c=(small_order_unit d)^n := by
      obtain ⟨n,HE⟩ := cubic_power_of_interval hr3 hN hM
        (by rw [hv]; linarith only [hl]) (hv ▸ hh) h0 h1.le (fun _ _ _ hJ hL hR => small_order_slice hd hr3 hr hJ (hv ▸ hL) hR)
      have hn : n≠0 := by
        intro hz
        rw [hz,pow_zero] at HE
        have H := congrArg (fun T : CubeMatrix => T 0 0) HE
        change -(x:ℤ)=1 at H
        omega
      exact ⟨n,Nat.pos_of_ne_zero hn,hu ▸ HE⟩
    rcases hd with rfl|rfl
    · apply gen (a:=1) (i:= -4) (j:=2) rfl _ (by decide)
      norm_num [cubeValue]; ring
    · apply gen (a:=1) (i:=6) (j:= -3) rfl _ (by decide)
      norm_num [cubeValue]; ring
  have point {d : ℕ} (hd : d=5 ∨ d=10) (hclass : D=d ∨ D=d^2) :
      ∃ n : ℕ, 0<n ∧ ((small_order_unit d)^n) (if D=d then 2 else 1) 0=0 := by
    have hd1 : 1<d := by omega
    let r := (d:ℝ)^((3:ℝ)⁻¹)
    have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<d by omega)) _
    have hr3 : r^3=(d:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
    rcases hclass with h|h
    · subst D
      have hZ : (x:ℤ)^3+1=(d:ℤ)*y^3 := by exact_mod_cast he
      have hn : (-(x:ℤ))^3+(d:ℤ)*(y:ℤ)^3=1 := by linear_combination -hZ
      have ⟨h0,h1⟩ := binomial_unit_interval (lt_of_pow_lt_pow_left₀ 3 hr.le (by rw [hr3,one_pow]; exact_mod_cast hd1)) hr3
        (by exact_mod_cast hy.ne') hn
      obtain ⟨n,hn,H⟩ := classify hd (b:=y) (c:=0) hr hr3 (by simpa [cubeMatrix_det] using hn)
        (by simpa [cubeValue] using h0) (by simpa [cubeValue] using h1)
      exact ⟨n,hn,by rw [←H,if_pos rfl]; rfl⟩
    · subst D
      have hs : (r^2)^3=((d^2:ℕ):ℝ) := by push_cast; rw [show (r^2)^3=(r^3)^2 by ring,hr3]
      have hZ : (x:ℤ)^3+1=(d:ℤ)^2*y^3 := by exact_mod_cast he
      have hN : (-(x:ℤ))^3+((d^2:ℕ):ℤ)*(y:ℤ)^3=1 := by push_cast; linear_combination -hZ
      have ⟨h0,h1⟩ := binomial_unit_interval (r:=r^2)
        (lt_of_pow_lt_pow_left₀ 3 (sq_nonneg _) (by rw [hs,one_pow]; exact_mod_cast (show 1<d^2 by exact one_lt_pow₀ hd1 (by decide)))) hs
        (by exact_mod_cast hy.ne') hN
      obtain ⟨n,hn,H⟩ := classify hd (b:=0) (c:=y) hr hr3 (by rw [cubeMatrix_det]; linear_combination -hZ)
        (by simpa [cubeValue] using h0) (by simpa [cubeValue] using h1)
      exact ⟨n,hn,by rw [←H,if_neg (by nlinarith only [hd1] : d^2≠d)]; rfl⟩
  rcases hD with rfl|rfl|rfl
  · obtain ⟨n,hn,H⟩ := point (d:=10) (Or.inr rfl) (Or.inl rfl)
    exact ten_unit_entry hn 2 (Or.inr rfl) H
  · obtain ⟨n,hn,H⟩ := point (d:=5) (Or.inl rfl) (Or.inr rfl)
    exact five_unit_linear hn H
  · obtain ⟨n,hn,H⟩ := point (d:=10) (Or.inr rfl) (Or.inr rfl)
    exact ten_unit_entry hn 1 (Or.inl rfl) H

/-- The multiplier of every original witness has a prime factor at least
seven, even before removal of its cube factors. -/
theorem witness_multiplier_prime_ge_seven {d x y : ℕ} (hdx : d<x) (he : x^3+1=d*y^3) :
    ∃ p : ℕ, p.Prime ∧ 7≤p ∧ p∣d := by
  by_contra! hbad
  have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at he
  have h3 : ¬3∣d := by
    intro h
    obtain ⟨p,hp,h5,hpd,hmod⟩ := witness_multiplier_prime_ge_five hdx he
    have hlt : p<7 := by by_contra! h7; exact hbad p hp h7 hpd
    have hm := hmod h
    interval_cases p <;> norm_num at *
  have supp {p : ℕ} (hp : p.Prime) (hpD : p∣d) : p=2 ∨ p=5 := by
    have hlt : p<7 := by by_contra! h7; exact hbad p hp h7 hpD
    have h2 := hp.two_le
    have hne : p≠3 := by rintro rfl; exact h3 hpD
    interval_cases p <;> norm_num at *
  obtain ⟨D,s,hs,hcf⟩ := extract_cubes hd
  have hDd : D∣d := ⟨s^3,hs⟩
  have hDx := (Nat.le_of_dvd hd hDd).trans_lt hdx
  have hD : D≠0 := by rintro rfl; simp at hs; omega
  have hE : x^3+1=D*(s*y)^3 := by rw [he,hs]; ring
  have hdvd : D∣100 := by
    apply (Nat.factorization_prime_le_iff_dvd hD (by decide)).mp
    intro p hp
    by_cases hpd : p∣D
    · have hpt : p∣10 := by rcases supp hp (hpd.trans hDd) with rfl|rfl <;> decide
      have hT := hp.factorization_pos_of_dvd (by decide : 10≠0) hpt
      have hlow : D.factorization p<3 := by
        by_contra! h
        exact hcf p hp ((hp.pow_dvd_iff_le_factorization hD).mpr h)
      rw [show (100:ℕ)=10^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  have no9 (h9 : D%9∈({0,3,4,5,6}:Finset ℕ)) : False := by
    obtain ⟨p,hp,hr,hh,_⟩ := multiplier_prime_mod_nine (by omega) hDx hE h9
    rcases supp hp (hh.trans hDd) with rfl|rfl <;> norm_num at hr
  have cases : ∀ k∈Finset.Icc 1 100, k∣100 → k∈({1,2,4,5,10,20,25,50,100}:Finset ℕ) := by decide
  have HH := cases D (Finset.mem_Icc.mpr ⟨by omega,Nat.le_of_dvd (by decide) hdvd⟩) hdvd
  simp only [Finset.mem_insert,Finset.mem_singleton] at HH
  rcases HH with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : s*y≠0 := by rintro h; simp [h] at hE
    exact fermatLastTheoremThree x 1 (s*y) (by omega) one_ne_zero hv (by simpa using hE)
  · have H := (positive_points_at_2_4 (Or.inl rfl)).mp hE
    omega
  · have H := (positive_points_at_2_4 (Or.inr rfl)).mp hE
    omega
  · exact no9 (by decide)
  · exact no_small_order_binomial (Or.inl rfl) hE
  · have H := (positive_points_at_17_20 (Or.inr rfl)).mp hE
    omega
  · exact no_small_order_binomial (Or.inr (Or.inl rfl)) hE
  · exact no9 (by decide)
  · exact no_small_order_binomial (Or.inr (Or.inr rfl)) hE

/-- For the raw multiplier of a website witness the binomial Thue
equation has exactly one integral solution with nonzero second coordinate. -/
theorem witness_unique_signed_point {D x y : ℕ} (hDx : D<x) (he : x^3+1=D*y^3)
    {A B : ℤ} (hB : B≠0) (hN : A^3+(D:ℤ)*B^3=1) : A= -(x:ℤ) ∧ B=(y:ℤ) := by
  obtain ⟨p,hp,h7,hpD⟩ := witness_multiplier_prime_ge_seven hDx he
  have hy : 0<y := by by_contra! h; simp [show y=0 by omega] at he
  have hd : 0<D := by by_contra! h; simp [show D=0 by omega] at he
  have hZ : (x:ℤ)^3+1=(D:ℤ)*y^3 := by exact_mod_cast he
  exact binomial_thue_unique_at_large_prime hp h7 hpD hB (by exact_mod_cast hy.ne') hN (by linear_combination -hZ) hd

/-- In particular, neither immediate neighbor of any positive integer
cube can serve as the multiplier in the original problem. -/
theorem witness_multiplier_not_next_to_cube {D x y : ℕ} (hDx : D<x) (he : x^3+1=D*y^3)
    (w : ℕ) : D≠w^3+1 ∧ w^3≠D+1 := by
  constructor
  · intro h
    have hZ : (D:ℤ)=(w:ℤ)^3+1 := by exact_mod_cast h
    have hval := (witness_unique_signed_point hDx he (A:= -(w:ℤ)) (B:=1) (by decide) (by linear_combination hZ)).1
    have hxw : x=w := by omega
    have hle := Nat.le_self_pow (by decide : 3≠0) w
    omega
  · intro h
    have hZ : (w:ℤ)^3=(D:ℤ)+1 := by exact_mod_cast h
    have hval := (witness_unique_signed_point hDx he (A:=(w:ℤ)) (B:= -1) (by decide) (by linear_combination hZ)).1
    omega

/-- Exact accepted statement with the unconditional signed uniqueness and
large-prime restriction on the cube-free multiplier. -/
theorem target_iff_unique_signed_point : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D x y : ℕ, 1<D ∧ D<x ∧ 0<y ∧ (∀ p : ℕ, p.Prime → ¬p^3∣D) ∧ x^3+1=D*y^3 ∧
      (∃ p : ℕ, p.Prime ∧ 7≤p ∧ p∣D) ∧
      ∀ A B : ℤ, B≠0 → A^3+(D:ℤ)*B^3=1 → A= -(x:ℤ) ∧ B=(y:ℤ) := by
  rw [target_iff_cubefree_multiplier]
  constructor
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he,witness_multiplier_prime_ge_seven hDx he,fun _ _ hn h => witness_unique_signed_point hDx he hn h⟩
  · rintro ⟨D,x,y,hd,hDx,hy,hcf,he,_,_⟩
    exact ⟨D,x,y,hd,hDx,hy,hcf,he⟩

/-- The divisor parametrization at k leaves a genuine noncube cofactor.
In particular twice the original multiplier is at most k³+1. -/
theorem witness_cofactor_at_k {x y k : ℕ} (hk : 0<k) (hkx : k<x)
    (he : x^3+1=(x-k)*y^3) :
    ∃ t : ℕ, k^3+1=(x-k)*t ∧ (∀ w : ℕ, t≠w^3) ∧ 2*(x-k)≤k^3+1 := by
  let D := x-k
  have hd : 0<D := by dsimp [D]; omega
  have hdx : D<x := by dsimp [D]; omega
  have hx : x=D+k := by dsimp [D]; omega
  have hdiv : D∣k^3+1 := by
    have h : D∣x^3+1 := ⟨y^3,he⟩
    rw [hx,show (D+k)^3+1=k^3+1+D*(D^2+3*D*k+3*k^2) by ring] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_right D _)).mpr h
  obtain ⟨t,ht⟩ := hdiv
  have hnc (w : ℕ) : t≠w^3 := by
    rintro rfl
    have hw : 0<w := by by_contra! h; simp [show w=0 by omega] at ht
    have hz : (k:ℤ)^3+1=(D:ℤ)*(w:ℤ)^3 := by exact_mod_cast ht
    have H := (witness_unique_signed_point hdx he (A:= -(k:ℤ)) (B:=w) (by exact_mod_cast hw.ne')
      (by linear_combination -hz)).1
    omega
  have ht0 : 0<t := by by_contra! h; simp [show t=0 by omega] at ht
  have ht1 := hnc 1
  have h2 : 2≤t := by norm_num at ht1; omega
  exact ⟨t,ht,hnc,ht ▸ by simpa [mul_comm] using Nat.mul_le_mul_left D h2⟩

/-- Eliminate D from the expression for y³ using D t = k³+1. The two
resulting factors differ from a multiple of one another by 3t. -/
theorem cofactor_at_k_factorization {D k t y : ℕ} (hD : 0<D) (hk : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) :
    let S := k^2-k+1+t
    y^3=D^2+3*D*k+3*k^2+t ∧ ∃ R : ℕ, R+3*t=S*(S+3*k) ∧ S*R=t^2*y^3 := by
  let S := k^2-k+1+t
  have hle : k≤k^2 := Nat.le_self_pow (by decide) _
  have hs : (S:ℤ)=(k:ℤ)^2-k+1+t := by simp [S,Nat.cast_sub hle]
  have h1 : 3*t≤S*(S+3*k) := by
    have ht : t+1≤S := by dsimp [S]; omega
    have H := Nat.mul_le_mul ht (show t+1≤S+3*k by omega)
    nlinarith only [H,Nat.zero_le ((t-1)^2),Nat.le_self_pow (by decide : 2≠0) t]
  let R := S*(S+3*k)-3*t
  have hR : R+3*t=S*(S+3*k) := Nat.sub_add_cancel h1
  have hy : y^3=D^2+3*D*k+3*k^2+t := by
    apply Nat.eq_of_mul_eq_mul_left hD
    calc _ = (D+k)^3+1 := he.symm
         _ = D*(D^2+3*D*k+3*k^2)+(k^3+1) := by ring
         _ = _ := by rw [hk]; ring
  refine ⟨hy,R,hR,?_⟩
  have hRZ : (R:ℤ)+3*t=(S:ℤ)*(S+3*k) := by exact_mod_cast hR
  have hkZ : (k:ℤ)^3+1=(D:ℤ)*t := by exact_mod_cast hk
  have hyZ : (y:ℤ)^3=(D:ℤ)^2+3*D*k+3*(k:ℤ)^2+t := by exact_mod_cast hy
  exact_mod_cast (calc
    (S:ℤ)*R = ((k:ℤ)^3+1)^2+3*k*t*(k^3+1)+3*(k:ℤ)^2*t^2+t^3 := by
      rw [show (R:ℤ)=S*(S+3*k)-3*t by linarith only [hRZ],hs]
      ring
    _ = (t:ℤ)^2*y^3 := by rw [hkZ,hyZ]; ring)

private theorem cofactor_split_cubes {g k t y S R : ℕ} (ht : 0<t) (hcop : t.Coprime S)
    (hR : R+3*t=S*(g*S+3*k)) (he : S*R=t^2*y^3) :
    (∃ w v : ℕ, S=w^3 ∧ R=t^2*v^3 ∧ ¬3∣S) ∨
    (∃ w v : ℕ, S=9*w^3 ∧ R=3*t^2*v^3 ∧ (t%9=1 ∨ t%9=8)) := by
  obtain ⟨U,hU⟩ : t^2∣R := (hcop.pow_left 2).dvd_of_dvd_mul_left (he ▸ dvd_mul_right _ _)
  have hpow : S*U=y^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ht 2)
    calc t^2*(S*U) = S*R := by rw [hU]; ring
         _ = _ := he
  have common {p : ℕ} (hp : p.Prime) (hS : p∣S) (h : p∣U) : p=3 := by
    have hd : p∣3*t := (Nat.dvd_add_iff_right (h.trans ⟨t^2,by rw [hU,mul_comm]⟩)).mpr (hR ▸ dvd_mul_of_dvd_left hS _)
    exact ((Nat.dvd_prime Nat.prime_three).mp ((hp.dvd_mul.mp hd).resolve_right
      (fun hpt => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpt hS)))).resolve_left hp.ne_one
  by_cases h3 : 3∣S
  · have ht3 : ¬3∣t := fun h => Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h h3)
    obtain ⟨s,hs⟩ := h3
    have hu3 : 3∣U := by
      have hd : 3∣R := (Nat.dvd_add_iff_left (dvd_mul_right 3 t)).mpr (hR ▸ dvd_mul_of_dvd_left ⟨s,hs⟩ _)
      rw [hU] at hd
      exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (fun h => ht3 (Nat.prime_three.dvd_of_dvd_pow h))
    obtain ⟨V,hV⟩ := hu3
    have hV3 : ¬3∣V := by
      rintro ⟨z,hz⟩
      have H : 9∣R := ⟨t^2*z,by rw [hU,hV,hz]; ring⟩
      have h9 : 9∣S*(g*S+3*k) := ⟨s*(g*s+k),by rw [hs]; ring⟩
      have bad := (Nat.dvd_add_iff_right H).mpr (hR ▸ h9)
      omega
    have hy3 : 3∣y := Nat.prime_three.dvd_of_dvd_pow (hpow ▸ dvd_mul_of_dvd_left ⟨s,hs⟩ _)
    obtain ⟨Y,hY⟩ := hy3
    have H : S*V=9*Y^3 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
      calc 3*(S*V) = S*U := by rw [hV]; ring
           _ = _ := by rw [hpow,hY]; ring
    have h9S : 9∣S := ((Nat.prime_three.coprime_iff_not_dvd.mpr hV3).pow_left 2).dvd_of_dvd_mul_right
      (show 9∣S*V from ⟨Y^3,H⟩)
    obtain ⟨W,hW⟩ := h9S
    have hWV : W*V=Y^3 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
      simpa only [hW,mul_assoc] using H
    have hc : W.Coprime V := by
      apply Nat.coprime_of_dvd
      intro p hp hW' hV'
      have hh := common hp (hW'.trans ⟨9,by rw [hW,mul_comm]⟩) (hV'.trans ⟨3,by rw [hV,mul_comm]⟩)
      exact hV3 (hh ▸ hV')
    obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hWV
    obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) (mul_comm V W ▸ hWV)
    have hR' : R=3*t^2*v^3 := by rw [hU,hV,hv]; ring
    have h27 : 27∣R+3*t := ⟨W*(3*g*W+k),by rw [hR,hW]; ring⟩
    have h9 : 9∣t*(t*v^3+1) := by
      obtain ⟨z,hz⟩ := h27
      exact ⟨z,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (by rw [hR'] at hz; linear_combination hz)⟩
    have ht9 := ((Nat.prime_three.coprime_iff_not_dvd.mpr ht3).pow_left 2).dvd_of_dvd_mul_left h9
    have hZ := (ZMod.natCast_eq_zero_iff _ 9).mpr ht9
    push_cast at hZ
    have residues : ∀ a b : ZMod 9, a*b^3+1=0 → a.val=1 ∨ a.val=8 := by decide
    exact Or.inr ⟨w,v,by rw [hW,hw],hR',by simpa only [ZMod.val_natCast] using residues t v hZ⟩
  · have hc : S.Coprime U := Nat.coprime_of_dvd (fun p hp hS hu => h3 (common hp hS hu ▸ hS))
    obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hpow
    obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) (mul_comm U S ▸ hpow)
    exact Or.inl ⟨w,v,hw,by rw [hU,hv],h3⟩

private def binaryQuadratic (a b c u v : ℤ) : ℤ := a*u^2+b*u*v+c*v^2

/-- Gauss reduction in the two variables needed for the Mordell equation.
The determinant-one change of variables is retained explicitly. -/
private theorem reduce_cofactor_quadratic (a : ℕ) (b c d : ℤ) (ha : 0<a) (hd : 0<d)
    (hdisc : 4*(a:ℤ)*c-b^2=d) :
    ∃ u v r s A B C : ℤ, u*s-v*r=1 ∧
      (∀ i j : ℤ, binaryQuadratic a b c (u*i+r*j) (v*i+s*j)=binaryQuadratic A B C i j) ∧
      0<A ∧ -A≤B ∧ B<A ∧ A≤C ∧ 3*A^2≤d ∧ 4*A*C-B^2=d := by
  induction a using Nat.strong_induction_on generalizing b c with
  | h a ih =>
    let n := (b+(a:ℤ))/(2*a)
    let B := b-2*(a:ℤ)*n
    let C := c-b*n+(a:ℤ)*n^2
    have haZ : 0<(a:ℤ) := by exact_mod_cast ha
    have h2 : 0<2*(a:ℤ) := by omega
    have hr := Int.emod_add_mul_ediv (b+(a:ℤ)) (2*a)
    have h0 := Int.emod_nonneg (b+(a:ℤ)) h2.ne'
    have h1 := Int.emod_lt_of_pos (b+(a:ℤ)) h2
    have hb1 : -(a:ℤ)≤B ∧ B<(a:ℤ) := by dsimp [B,n]; omega
    have hdc : 4*(a:ℤ)*C-B^2=d := by dsimp [B,C]; linear_combination hdisc
    have hC : 0<C := by
      by_contra! hh
      have bad := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*(a:ℤ) by omega) hh
      nlinarith only [bad,hd,hdc,sq_nonneg B]
    by_cases low : C<(a:ℤ)
    · have hcast : (C.toNat:ℤ)=C := Int.toNat_of_nonneg hC.le
      obtain ⟨u,v,r,s,A,b',c',hdet,hrep,hred⟩ := ih C.toNat (by omega) (-B) (a:ℤ) (by omega)
        (by rw [hcast]; linear_combination hdc)
      refine ⟨-n*u-v,u,-n*r-s,r,A,b',c',by linear_combination hdet,?_,hred⟩
      intro i j
      rw [←hrep i j,hcast]
      dsimp [binaryQuadratic,B,C]
      ring
    · have hsq := mul_nonneg (show 0≤(a:ℤ)+B by omega) (show 0≤(a:ℤ)-B by omega)
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt low) haZ.le
      refine ⟨1,0,-n,1,(a:ℤ),B,C,by ring,?_,haZ,hb1.1,hb1.2,by omega,by nlinarith only [hsq,hmul,hdc],hdc⟩
      intro i j
      dsimp [binaryQuadratic,B,C]
      ring

private def cofactorCubic (w z u v : ℤ) : ℤ := u^3-3*w*u*v^2+z*v^3
private def cofactorJacobian (w z u v : ℤ) : ℤ :=
  z*u^3-6*w^2*u^2*v+3*w*z*u*v^2+(2*w^3-z^2)*v^3

private theorem cofactor_mordell_identity {w z d : ℤ} (h : 4*w^3-z^2=d) (u v : ℤ) :
    (cofactorJacobian w z u v)^2+d*(cofactorCubic w z u v)^2=
      4*(binaryQuadratic w (-z) (w^2) u v)^3 := by
  rw [←h]
  dsimp [binaryQuadratic,cofactorJacobian,cofactorCubic]
  ring

private theorem reducible_cofactor_cubic {w z u v r s : ℤ} (hdet : u*s-v*r=1)
    (hz : cofactorCubic w z u v=0) :
    ∃ n : ℤ, z=3*w*n-n^3 ∧ 4*w^3-z^2=(4*w-n^2)*(w-n^2)^2 := by
  have hvu : v∣u^3 := ⟨3*w*u*v-z*v^2,by dsimp [cofactorCubic] at hz; linear_combination hz⟩
  have hrel : v∣u*s-1 := ⟨r,by linear_combination hdet⟩
  have hd : v∣(u*s)^3 := by rw [mul_pow]; exact dvd_mul_of_dvd_left hvu _
  have hd' : v∣(u*s)^3-1 := by
    rw [show (u*s)^3-1=(u*s-1)*((u*s)^2+u*s+1) by ring]
    exact dvd_mul_of_dvd_left hrel _
  have hvone : v∣1 := by simpa only [sub_sub_cancel] using dvd_sub hd hd'
  obtain hv|hv := Int.isUnit_iff.mp (isUnit_of_dvd_one hvone)
  · subst v
    have heq : z=3*w*u-u^3 := by dsimp [cofactorCubic] at hz; linear_combination hz
    exact ⟨u,heq,by rw [heq]; ring⟩
  · subst v
    have heq : z=3*w*(-u)-(-u)^3 := by dsimp [cofactorCubic] at hz; linear_combination hz.symm
    exact ⟨-u,heq,by rw [heq]; ring⟩

/-- A cube on the quadratic side at k gives either an integral root
of the associated cubic or a nonzero representation with a small leading
coefficient. The bound depends only on t. -/
theorem cofactor_mordell_alternatives {k t w : ℕ} (h : k^2-k+1+t=w^3) :
    (∃ n : ℤ, 2*(k:ℤ)-1=3*w*n-n^3 ∧ 4*(t:ℤ)+3=(4*w-n^2)*((w:ℤ)-n^2)^2) ∨
    ∃ A B C f g : ℤ, 0<A ∧ -A≤B ∧ B<A ∧ A≤C ∧ 3*A^2≤4*(t:ℤ)+3 ∧
      4*A*C-B^2=4*(t:ℤ)+3 ∧ f≠0 ∧ g^2+(4*(t:ℤ)+3)*f^2=4*A^3 := by
  let z : ℤ := 2*(k:ℤ)-1
  let d : ℤ := 4*(t:ℤ)+3
  have hw : 0<w := by by_contra! hz; simp [show w=0 by omega] at h
  have hh := congrArg (fun s : ℕ => (s:ℤ)) h
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hh
  have he : 4*(w:ℤ)^3-z^2=d := by dsimp [z,d]; linear_combination -4*hh
  obtain ⟨u,v,r,s,A,B,C,hdet,hrep,hA,hBl,hBh,hC,hsize,hdisc⟩ :=
    reduce_cofactor_quadratic w (-z) ((w:ℤ)^2) d hw (by dsimp [d]; positivity) (by linear_combination he)
  have hval : binaryQuadratic w (-z) (w^2) u v=A := by simpa [binaryQuadratic] using hrep 1 0
  have hi := cofactor_mordell_identity he u v
  rw [hval] at hi
  by_cases hf : cofactorCubic w z u v=0
  · obtain ⟨n,hn,hd⟩ := reducible_cofactor_cubic hdet hf
    exact Or.inl ⟨n,hn,he.symm.trans hd⟩
  · exact Or.inr ⟨A,B,C,_,_,hA,hBl,hBh,hC,hsize,hdisc,hf,hi⟩

set_option maxRecDepth 10000 in
/-- For these five cofactors the quadratic k²-k+1+t is never a cube,
at any height. Their negative quadratic discriminants are -11, -19,
-43, -67 and -163. -/
theorem no_cofactor_quadratic_cube {t : ℕ} (ht : t∈({2,4,10,16,40}:Finset ℕ)) (k w : ℕ) :
    k^2-k+1+t≠w^3 := by
  intro he
  let d := 4*t+3
  have hd : d∈({11,19,43,67,163}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
    dsimp [d]; omega
  have small : 0<d ∧ d≤163 ∧ 11≤d := by simp only [Finset.mem_insert,Finset.mem_singleton] at hd; omega
  have hp : d.Prime := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with h|h|h|h|h <;> rw [h] <;> decide
  have hdZ : (d:ℤ)=4*(t:ℤ)+3 := by simp [d]
  have hdle : (d:ℤ)≤163 := by exact_mod_cast small.2.1
  have hdlo : 11≤(d:ℤ) := by exact_mod_cast small.2.2
  rcases cofactor_mordell_alternatives he with ⟨n,_,hn⟩|⟨A,B,C,f,g,hA,hBl,hBh,_,hsize,hdisc,hf,hid⟩
  · let q := (w:ℤ)-n^2
    have H : (d:ℤ)=(3*n^2+4*q)*q^2 := by rw [hdZ,hn]; dsimp [q]; ring
    have hqdiv : q.natAbs^2∣d := by
      have hh : q^2∣(d:ℤ) := ⟨3*n^2+4*q,by rw [H,mul_comm]⟩
      simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
    have hs := Nat.le_of_dvd small.1 hqdiv
    have hqa : q.natAbs=1 := by
      rcases (Nat.dvd_prime hp).mp ((dvd_pow_self q.natAbs (by decide : 2≠0)).trans hqdiv) with h1|h1
      · exact h1
      · rw [h1] at hs
        nlinarith only [hs,small.2.2,sq_nonneg ((d:ℤ)-1)]
    have hqabs : |q|=1 := by rw [←Int.natCast_natAbs,hqa]; rfl
    have hq : q=1 ∨ q= -1 := (abs_eq (by decide : (0:ℤ)≤1)).mp hqabs
    have hnb : -8≤n ∧ n≤8 := by
      have hn2 : 3*n^2≤167 := by
        rcases hq with h|h <;> rw [h] at H <;> norm_num at H <;> omega
      constructor
      · by_contra! h
        have hh : n≤ -9 := by omega
        nlinarith only [hn2,hh,sq_nonneg (n+9)]
      · by_contra! h
        have hh : 9≤n := by omega
        nlinarith only [hn2,hh,sq_nonneg (n-9)]
    have tab : ∀ D∈({11,19,43,67,163}:Finset ℕ), ∀ j∈Finset.Icc (-8:ℤ) 8, ∀ q∈({1,-1}:Finset ℤ),
        (D:ℤ)≠(3*j^2+4*q)*q^2 := by decide
    exact tab d hd n (Finset.mem_Icc.mpr hnb) q (by simpa using hq) H
  · rw [←hdZ] at hdisc hid hsize
    have h7 : A≤7 := by
      by_contra! h
      have hh : 8≤A := by omega
      nlinarith only [hsize,hh,hdle,sq_nonneg (A-8)]
    have tab : ∀ D∈({11,19,43,67,163}:Finset ℕ), ∀ a∈Finset.Icc (1:ℤ) 7, ∀ b∈Finset.Icc (-7:ℤ) 7,
        -a≤b → b<a → 3*a^2≤D → 4*a∣(D:ℤ)+b^2 → a=1 := by decide
    have h1 := tab d hd A (Finset.mem_Icc.mpr (by omega)) B (Finset.mem_Icc.mpr (by omega))
      hBl hBh hsize ⟨C,by linarith only [hdisc]⟩
    rw [h1] at hid
    have hf1 : 1≤f^2 := by have := sq_pos_of_ne_zero hf; omega
    have hmul := mul_le_mul_of_nonneg_left hf1 (show 0≤(d:ℤ) by positivity)
    have hg := sq_nonneg g
    norm_num at hid hmul
    omega

/-- With q=w-n² and k+1=t a, a large root would make
|(4 n-3 a q²) 4 t| smaller than 4 t. The resulting equality forces
|n| at most eighteen, yielding a uniform bound before any finite check. -/
private theorem cofactor_root_bounds {n q t k a : ℤ} (ht : 2≤t) (htk : t≤k+1) (hka : k+1=t*a)
    (hd : 4*t+3=q^2*(3*n^2+4*q)) (hz : 2*k-1=2*n^3+3*n*q) :
    |n|<32 ∧ |q|<500 := by
  let N := |n|
  let Q := |q|
  have hn0 : 0≤N := abs_nonneg _
  have hq0 : 0≤Q := abs_nonneg _
  have hns : N^2=n^2 := sq_abs _
  have hqs : Q^2=q^2 := sq_abs _
  have hqlo : -Q≤q := neg_abs_le _
  have hq1 : 1≤Q := by
    by_contra! h
    have heq : |q|=0 := by change Q=0; omega
    rw [abs_eq_zero.mp heq] at hd
    norm_num at hd
    omega
  have hQ2 : 1≤Q^2 := by nlinarith only [hq1,sq_nonneg (Q-1)]
  have hden : 4*t+3=Q^2*(3*N^2+4*q) := by rw [hns,hqs,hd]
  have hpos : 1≤3*N^2+4*q := by
    by_contra! h
    have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Q) (show 3*N^2+4*q≤0 by omega)
    omega
  have hn3 : n^3≤N^3 := (le_abs_self (n^3)).trans_eq (abs_pow n 3)
  have hnq : n*q≤N*Q := by simpa only [N,Q,abs_mul] using le_abs_self (n*q)
  have hu : 4*t+3≤4*N^3+6*N*Q+9 := by linarith only [htk,hz,hn3,hnq]
  have hqbd : Q^2≤4*N^3+6*N*Q+9 := (le_mul_of_one_le_right (sq_nonneg Q) hpos).trans (hden ▸ hu)
  have cancel {a b c : ℤ} (h : c*a≤c*b) (hc : 0<c) : a≤b :=
    le_of_not_gt fun hh => h.not_gt (mul_lt_mul_of_pos_left hh hc)
  have hN : N<32 := by
    by_contra! hn
    have hsmall : 2*Q<N^2 := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_left h hn0
      have hw : Q*Q≤Q*(14*N+9) := by nlinarith only [hh,hqbd,hq1]
      have h2 := cancel hw (by omega)
      nlinarith only [h2,h,hn,sq_nonneg (N-32)]
    have hbig : N^2≤3*N^2+4*q := by linarith only [hsmall,hqlo]
    have h3 : (3:ℤ)^3≤N^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    have h8 : Q^2≤8*N := by
      apply cancel (c:=N^2) _ (sq_pos_of_pos (by omega))
      have hstep := (mul_le_mul_of_nonneg_left hbig (sq_nonneg Q)).trans (hden ▸ hu)
      have hnq' := mul_le_mul_of_nonneg_left hsmall.le hn0
      nlinarith only [hstep,hnq',h3]
    have h2q : 2*Q≤N := by
      by_contra! h
      have hh := mul_pos (show 0<2*Q-N by omega) (show 0<2*Q+N by omega)
      nlinarith only [hh,h8,mul_nonneg hn0 (show 0≤N-32 by omega)]
    let P := 4*n-3*a*q^2
    have hP : P*(4*t)= -(2*n*(q^3+6)+18*q^2) := by
      dsimp [P]
      calc (4*n-3*a*q^2)*(4*t) = 4*n*((4*t+3)-3)-12*q^2*(t*a) := by ring
           _ = _ := by rw [hd,←hka]; linear_combination -6*q^2*hz
    have hab : |q^3+6|≤Q^3+6 := by
      calc |q^3+6| ≤ |q^3|+|(6:ℤ)| := abs_add_le _ _
           _ = Q^3+6 := by rw [abs_pow]; norm_num [Q]
    have hnorm : |P*(4*t)|≤2*N*(Q^3+6)+18*Q^2 := by
      rw [hP,abs_neg]
      have H := abs_add_le (2*n*(q^3+6)) (18*q^2)
      simp only [abs_mul,abs_pow] at H
      norm_num at H
      rw [←hqs] at H ⊢
      exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left hab (by positivity : 0≤2*N)) _)
    have hlt : 2*N*(Q^3+6)+18*Q^2<4*t := by
      have hl : 3*N^2-2*N≤3*N^2+4*q := by linarith only [h2q,hqlo]
      have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg Q)
      have gap : N^2+12*N+22<3*N^2-2*N := by nlinarith only [hn,sq_nonneg (N-32)]
      have H := mul_lt_mul_of_pos_right gap (sq_pos_of_pos (by omega : 0<Q))
      have H2 := mul_le_mul_of_nonneg_left h2q (mul_nonneg hn0 (sq_nonneg Q))
      have H3 := mul_le_mul_of_nonneg_left hQ2 hn0
      nlinarith only [H,H2,H3,hQ2,hl',hden]
    have hzero : P=0 := by
      by_contra hne
      have h1 : 1≤|P| := by have := abs_pos.mpr hne; omega
      have H := mul_le_mul_of_nonneg_right h1 (show 0≤4*t by omega)
      rw [abs_mul,abs_of_nonneg (show 0≤4*t by omega)] at hnorm
      linarith only [H,hnorm,hlt]
    have hlinear : n*(q^3+6)= -(9*q^2) := by rw [hzero] at hP; nlinarith only [hP]
    have hal := congrArg (fun x : ℤ => |x|) hlinear
    simp only [abs_mul,abs_neg,abs_pow] at hal
    norm_num at hal
    rw [←hqs] at hal
    change N*|q^3+6|=9*Q^2 at hal
    have hlower : Q^2≤2*|q^3+6| := by
      rw [hqs]
      by_cases h : 1≤q
      · nlinarith only [mul_nonneg (show 0≤q-1 by omega) (sq_nonneg q),le_abs_self (q^3+6),sq_nonneg q]
      by_cases h' : q≤ -3
      · nlinarith only [mul_nonneg (show 0≤ -q-3 by omega) (sq_nonneg q),neg_abs_le (q^3+6),h',sq_nonneg (q+3)]
      have hm : -2≤q := by omega
      have hM : q≤0 := by omega
      interval_cases q <;> norm_num
    have H := mul_le_mul_of_nonneg_left hlower hn0
    have HH := mul_le_mul_of_nonneg_right hn (sq_nonneg Q)
    nlinarith only [H,HH,hal,hQ2]
  have hNN : N^3≤(31:ℤ)^3 := pow_le_pow_left₀ hn0 (by omega) 3
  have hNQ := mul_le_mul_of_nonneg_right (show N≤31 by omega) hq0
  refine ⟨hN,?_⟩
  change Q<500
  by_contra! h
  nlinarith only [hqbd,hNN,hNQ,h,sq_nonneg (Q-500)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem cofactor_root_candidate {n q t k : ℤ} (ht : 2≤t) (hk : 0<k) (htk : t≤k+1) (hdiv : t∣k+1)
    (hd : 4*t+3=q^2*(3*n^2+4*q)) (hz : 2*k-1=2*n^3+3*n*q) :
    n=5 ∧ q= -1 ∧ t=17 ∧ k=118 := by
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨hn,hq⟩ := cofactor_root_bounds ht htk ha hd hz
  have table : ∀ N∈Finset.Icc (-31:ℤ) 31, ∀ Q∈Finset.Icc (-499:ℤ) 499,
      let d := Q^2*(3*N^2+4*Q)
      let z := 2*N^3+3*N*Q
      11≤d → d%4=3 → 1≤z → z%2=1 → d-3∣2*(z+3) → N=5 ∧ Q= -1 := by decide +kernel
  have hboxn := abs_lt.mp hn
  have hboxq := abs_lt.mp hq
  have hh := table n (Finset.mem_Icc.mpr (by omega)) q (Finset.mem_Icc.mpr (by omega))
  dsimp only at hh
  rw [←hd,←hz] at hh
  obtain ⟨rfl,rfl⟩ := hh (by omega) (by omega) (by omega) (by omega) ⟨a,by linear_combination 4*ha⟩
  norm_num at hd hz
  omega

/-- In the coprime cube branch the associated monic cubic has no
integral root. Reduction therefore always yields a nonzero value of its
binary cubic form with a leading coefficient bounded in terms of t. -/
theorem primitive_cofactor_mordell_reduction {D k t y w : ℕ} (hD : 0<D) (hk : 0<k) (ht : 2≤t)
    (hkt : k^3+1=D*t) (he : (D+k)^3+1=D*y^3) (hc : t.Coprime (k^2-k+1))
    (hw : k^2-k+1+t=w^3) :
    (∀ n : ℤ, n^3-3*(w:ℤ)*n+(2*(k:ℤ)-1)≠0) ∧
    ∃ A B C f g : ℤ, 0<A ∧ -A≤B ∧ B<A ∧ A≤C ∧ 3*A^2≤4*(t:ℤ)+3 ∧
      4*A*C-B^2=4*(t:ℤ)+3 ∧ f≠0 ∧ g^2+(4*(t:ℤ)+3)*f^2=4*A^3 := by
  have htdiv : t∣k+1 := hc.dvd_of_dvd_mul_right (by rw [←cubic_factor k,hkt]; exact dvd_mul_left _ _)
  have htk := Nat.le_of_dvd (by omega : 0<k+1) htdiv
  obtain ⟨a,ha⟩ := htdiv
  have hDiv : (t:ℤ)∣(k:ℤ)+1 := ⟨a,by exact_mod_cast ha⟩
  have hh := congrArg (fun a : ℕ => (a:ℤ)) hw
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hh
  have hdisc : 4*(w:ℤ)^3-(2*(k:ℤ)-1)^2=4*(t:ℤ)+3 := by linear_combination -4*hh
  have noRoot (n : ℤ) (hz : 2*(k:ℤ)-1=3*w*n-n^3) : False := by
    let q := (w:ℤ)-n^2
    have hd : 4*(t:ℤ)+3=q^2*(3*n^2+4*q) := by rw [←hdisc,hz]; dsimp [q]; ring
    have hzn : 2*(k:ℤ)-1=2*n^3+3*n*q := by dsimp [q]; linear_combination hz
    obtain ⟨_,_,htt,hkk⟩ := cofactor_root_candidate (by exact_mod_cast ht) (by exact_mod_cast hk)
      (by exact_mod_cast htk) hDiv hd hzn
    have ht17 : t=17 := by exact_mod_cast htt
    have hk118 : k=118 := by exact_mod_cast hkk
    subst t
    subst k
    norm_num at hkt
    have hDen : D=96649 := by omega
    subst D
    have hy := (cofactor_at_k_factorization hD (k:=118) (t:=17) (by decide) he).1
    norm_num at hy
    have h19 := congrArg (fun a : ℕ => (a : ZMod 19)) hy
    push_cast at h19
    have obs : ∀ a : ZMod 19, a^3≠9375284736 := by decide
    exact obs y h19
  refine ⟨fun n hn => noRoot n (by linear_combination hn),?_⟩
  rcases cofactor_mordell_alternatives hw with ⟨n,hn,_⟩|h
  · exact (noRoot n hn).elim
  · exact h

/-- The two equations at the complementary divisor exclude two residue
classes for t independently of the size of k or D. -/
theorem cofactor_residues_nine {D k t y : ℕ} (hk : k^3+1=D*t)
    (hy : y^3=D^2+3*D*k+3*k^2+t) : t%9≠1 ∧ t%9≠3 := by
  have hk' := congrArg (fun a : ℕ => (a : ZMod 9)) hk
  have hy' := congrArg (fun a : ℕ => (a : ZMod 9)) hy
  push_cast at hk' hy'
  have table : ∀ K M T Y : ZMod 9, K^3+1=M*T → Y^3=M^2+3*M*K+3*K^2+T →
      T.val≠1 ∧ T.val≠3 := by decide
  simpa only [ZMod.val_natCast] using table k D t y hk' hy'

/-- In the coprime case the two possible cube factorizations have
different local conditions at three and at seven. -/
theorem coprime_cofactor_residue_filter {D k t y : ℕ} (hD : 0<D) (hk : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) (hc : t.Coprime (k^2-k+1)) :
    ((t%9=4 ∨ t%9=5 ∨ t%9=7) ∧ t%7≠6) ∨ (t%9=8 ∧ t%7≠3 ∧ t%7≠5) := by
  obtain ⟨hy,R,hR,hprod⟩ := cofactor_at_k_factorization hD hk he
  have ht : 0<t := by by_contra! h; simp [show t=0 by omega] at hk
  have castAt {w v c b : ℕ} (hS : k^2-k+1+t=c*w^3) (hU : R=b*t^2*v^3) (p : ℕ) :
      (k:ZMod p)^2-k+1+t=c*(w:ZMod p)^3 ∧
      (b:ZMod p)*t^2*v^3+3*t=(c*(w:ZMod p)^3)*(c*w^3+3*k) := by
    have hA := congrArg (fun a : ℕ => (a : ZMod p)) hS
    have hB := congrArg (fun a : ℕ => (a : ZMod p))
      (show b*t^2*v^3+3*t=(c*w^3)*(c*w^3+3*k) by rw [←hS,←hU]; exact hR)
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hA hB
    exact ⟨hA,hB⟩
  rcases cofactor_split_cubes (g:=1) ht (Nat.coprime_add_self_right.mpr hc)
    (by simpa only [one_mul] using hR) hprod with ⟨w,v,hw,hv,h3⟩|⟨w,v,hw,hv,ht9⟩
  · have red (p : ℕ) := castAt (c:=1) (b:=1) (by simpa using hw) (by simpa using hv) p
    simp only [Nat.cast_one,one_mul] at red
    have hW3 : w%3≠0 := fun h => h3 (hw ▸ (Nat.dvd_of_mod_eq_zero h).trans (dvd_pow_self w (by decide : 3≠0)))
    have tab9 : ∀ K T W V : ZMod 9, K^2-K+1+T=W^3 → T^2*V^3+3*T=W^3*(W^3+3*K) →
        W.val%3≠0 → T.val=4 ∨ T.val=5 ∨ T.val=7 := by decide
    have tab7 : ∀ K T W V : ZMod 7, K^2-K+1+T=W^3 → T^2*V^3+3*T=W^3*(W^3+3*K) → T.val≠6 := by decide
    have H := tab9 k t w v (red 9).1 (red 9).2
    simp only [ZMod.val_natCast] at H
    exact Or.inl ⟨H (by omega),by simpa only [ZMod.val_natCast] using tab7 k t w v (red 7).1 (red 7).2⟩
  · have red := castAt hw hv 7
    have tab7 : ∀ K T W V : ZMod 7, K^2-K+1+T=9*W^3 →
        3*T^2*V^3+3*T=(9*W^3)*(9*W^3+3*K) → T.val≠3 ∧ T.val≠5 := by decide
    have h7 := tab7 k t w v (by simpa using red.1) (by simpa using red.2)
    exact Or.inr ⟨ht9.resolve_left (cofactor_residues_nine hk hy).1,by simpa only [ZMod.val_natCast] using h7⟩

/-- In each excluded congruence class the quadratic factor must share a
prime one modulo three with the complementary divisor. -/
theorem cofactor_requires_split_prime {D k t y : ℕ} (hD : 0<D) (hk : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) (hr : t%9=2 ∨ (t%9=8 ∧ (t%7=3 ∨ t%7=5))) :
    ∃ p : ℕ, p.Prime ∧ p∣t ∧ p∣k^2-k+1 ∧ p%3=1 := by
  by_contra hn
  have hcop : t.Coprime (k^2-k+1) := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpq
    have hp3 : p≠3 := by rintro rfl; omega
    exact hn ⟨p,hp,hpt,hpq,quadratic_prime_mod_three hp hp3 hpq⟩
  have h := coprime_cofactor_residue_filter hD hk he hcop
  omega

/-- For every n, the two entire prime-power families shown here are
excluded as complementary divisors, independently of k. -/
theorem cofactor_excludes_inert_powers {D k t y : ℕ} (hD : 0<D) (hk : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) (n : ℕ) : t≠2^(6*n+1) ∧ t≠17^(6*n+1) := by
  have cycle (p m : ℕ) [NeZero m] (h : (p:ZMod m)^6=1) : p^(6*n+1)%m=p%m := by
    have hZ : ((p^(6*n+1):ℕ):ZMod m)=(p:ZMod m) := by
      push_cast
      rw [pow_succ,pow_mul,h,one_pow,one_mul]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hZ
  have exclude {P : ℕ} (hP : P.Prime) (hP3 : P%3≠1)
      (hr : P^(6*n+1)%9=2 ∨ (P^(6*n+1)%9=8 ∧ (P^(6*n+1)%7=3 ∨ P^(6*n+1)%7=5))) :
      t≠P^(6*n+1) := by
    intro h
    obtain ⟨p,hp,hpt,_,hp3⟩ := cofactor_requires_split_prime hD hk he (h ▸ hr)
    rw [h] at hpt
    have hEq := ((Nat.dvd_prime hP).mp (hp.dvd_of_dvd_pow hpt)).resolve_left hp.ne_one
    exact hP3 (hEq ▸ hp3)
  constructor
  · exact exclude Nat.prime_two (by decide) (Or.inl (cycle 2 9 (by decide)))
  · exact exclude (by decide : Nat.Prime 17) (by decide)
      (Or.inr ⟨cycle 17 9 (by decide), Or.inl (cycle 17 7 (by decide))⟩)

/-- The five negative discriminants treated above exclude the corresponding
complementary divisors for the original equation. -/
theorem cofactor_excludes_five_values {D k t y : ℕ} (hD : 0<D) (hk : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) : t∉({2,4,10,16,40}:Finset ℕ) := by
  intro ht
  have htt := ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at htt
  obtain ⟨hy,R,hR,hprod⟩ := cofactor_at_k_factorization hD hk he
  have hcop : t.Coprime (k^2-k+1) := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpq
    have h40 : t∣(80:ℕ) := by rcases htt with h|h|h|h|h <;> rw [h] <;> decide
    have hp80 := hpt.trans h40
    have hp05 : p=2 ∨ p=5 := by
      have hd : p∣(2:ℕ)^4*5 := hp80
      rcases hp.dvd_mul.mp hd with h|h
      · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
      · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hp.ne_one)
    have hmod := quadratic_prime_mod_three hp (by omega) hpq
    omega
  have ht0 : 0<t := by omega
  rcases cofactor_split_cubes (g:=1) ht0 (Nat.coprime_add_self_right.mpr hcop)
    (by simpa only [one_mul] using hR) hprod with ⟨w,_,hw,_⟩|⟨_,_,_,_,hr⟩
  · exact no_cofactor_quadratic_cube ht k w hw
  · have hn := (cofactor_residues_nine hk hy).1
    omega

/-- The exact website target with a complementary divisor at least five,
the local restrictions at nine, and the quadratic cofactor exclusions. -/
theorem target_iff_restricted_cofactor_at_k : (type_of% @OMA.S_mo_415350.main) ↔
    ∃ D k t y : ℕ, 0<D ∧ 0<k ∧ 5≤t ∧ k^3+1=D*t ∧ y^3=D^2+3*D*k+3*k^2+t ∧
      (∀ w : ℕ, t≠w^3) ∧ t%9≠1 ∧ t%9≠3 ∧ t∉({2,4,10,16,40}:Finset ℕ) ∧
      (∀ n : ℕ, t≠2^(6*n+1) ∧ t≠17^(6*n+1)) ∧ ((t%9=2 ∨ (t%9=8 ∧ (t%7=3 ∨ t%7=5))) →
        ∃ p : ℕ, p.Prime ∧ p∣t ∧ p∣k^2-k+1 ∧ p%3=1) := by
  constructor
  · rintro ⟨x,y,k,_,_,hk,hkx,he⟩
    let D := x-k
    have hD : 0<D := by dsimp [D]; omega
    have hx : D+k=x := by dsimp [D]; omega
    have hE : (D+k)^3+1=D*y^3 := by rw [hx]; exact he
    obtain ⟨t,hkt,hnc,_⟩ := witness_cofactor_at_k hk hkx he
    have hkt' : k^3+1=D*t := hkt
    have hy := (cofactor_at_k_factorization hD hkt' hE).1
    obtain ⟨h1,h3⟩ := cofactor_residues_nine hkt' hy
    have hn := cofactor_excludes_five_values hD hkt' hE
    have h5 : 5≤t := by
      have hh := hn
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      have h0 := hnc 0
      norm_num at h0
      omega
    exact ⟨D,k,t,y,hD,hk,h5,hkt',hy,hnc,h1,h3,hn,cofactor_excludes_inert_powers hD hkt' hE,
      cofactor_requires_split_prime hD hkt' hE⟩
  · rintro ⟨D,k,t,y,hD,hk,ht,hkt,hy,_⟩
    have hy0 : 0<y := by by_contra! h; simp [show y=0 by omega] at hy; omega
    refine ⟨D+k,y,k,by omega,hy0,hk,by omega,?_⟩
    rw [Nat.add_sub_cancel,hy]
    calc (D+k)^3+1 = D*(D^2+3*D*k+3*k^2)+(k^3+1) := by ring
         _ = _ := by rw [hkt]; ring

/-- Divide t and the quadratic factor by their gcd. For every witness
the sum of the two resulting coprime integers is a cube prime to three
or nine times a cube. The same cube root necessarily divides y. -/
theorem normalized_cofactor_split {D k t y : ℕ} (hD : 0<D) (hkt : k^3+1=D*t)
    (he : (D+k)^3+1=D*y^3) :
    let s := k^2-k+1
    let g := Nat.gcd t s
    let T := t/g
    let m := s/g
    T.Coprime m ∧ ∃ a : ℕ, k+1=T*a ∧ D=m*a ∧
      ((∃ w v : ℕ, m+T=w^3 ∧ ¬3∣w ∧ y=w*v) ∨
       (∃ w v : ℕ, m+T=9*w^3 ∧ y=3*w*v ∧ (T%9=1 ∨ T%9=8))) := by
  let s := k^2-k+1
  let g := Nat.gcd t s
  let T := t/g
  let m := s/g
  have ht : 0<t := by by_contra! h; simp [show t=0 by omega] at hkt
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ht
  have hgt : g*T=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgs : g*m=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hT : 0<T := by
    by_contra hz
    have hzero : T=0 := Nat.eq_zero_of_not_pos hz
    rw [hzero,Nat.mul_zero] at hgt
    omega
  have hcop : T.Coprime m := Nat.coprime_div_gcd_div_gcd hg
  have hn : (k+1)*m=D*T := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g*((k+1)*m) = (k+1)*(g*m) := by ring
         _ = k^3+1 := by rw [hgs]; exact (cubic_factor k).symm
         _ = _ := by rw [hkt,←hgt]; ring
  obtain ⟨a,ha⟩ := hcop.dvd_of_dvd_mul_right (show T∣(k+1)*m from ⟨D,by rw [hn,mul_comm]⟩)
  have hDa : D=m*a := Nat.eq_of_mul_eq_mul_left hT (by rw [ha] at hn; linear_combination -hn)
  obtain ⟨_,R,hR,hprod⟩ := cofactor_at_k_factorization hD hkt he
  change R+3*t=(s+t)*(s+t+3*k) at hR
  change (s+t)*R=t^2*y^3 at hprod
  have hst : s+t=g*(m+T) := by rw [mul_add,hgs,hgt]
  have hgR : g∣R := (Nat.dvd_add_iff_left (show g∣3*t from ⟨3*T,by rw [←hgt]; ring⟩)).mpr
    (hR ▸ dvd_mul_of_dvd_left ⟨m+T,hst⟩ _)
  obtain ⟨U,hU⟩ := hgR
  have hrel : U+3*T=(m+T)*(g*(m+T)+3*k) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g*(U+3*T) = R+3*t := by rw [←hgt,hU]; ring
         _ = _ := by rw [hR,hst]; ring
  have hnorm : (m+T)*U=T^2*y^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g^2*((m+T)*U) = (s+t)*R := by rw [hst,hU]; ring
         _ = _ := by rw [hprod,←hgt]; ring
  refine ⟨hcop,a,ha,hDa,?_⟩
  rcases cofactor_split_cubes hT (Nat.coprime_add_self_right.mpr hcop) hrel hnorm with
    ⟨w,v,hw,hv,h3⟩|⟨w,v,hw,hv,h9⟩
  · have hy : y^3=(w*v)^3 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hT 2)
      calc T^2*y^3 = (m+T)*U := hnorm.symm
           _ = _ := by rw [hw,hv]; ring
    have hw3 : ¬3∣w := fun h => h3 (hw ▸ h.trans (dvd_pow_self w (by decide : 3≠0)))
    exact Or.inl ⟨w,v,hw,hw3,Nat.pow_left_injective (by decide : 3≠0) hy⟩
  · have hy : y^3=(3*w*v)^3 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hT 2)
      calc T^2*y^3 = (m+T)*U := hnorm.symm
           _ = _ := by rw [hw,hv]; ring
    exact Or.inr ⟨w,v,hw,Nat.pow_left_injective (by decide : 3≠0) hy,h9⟩

/-- In the nine-times-a-cube branch a factor of three excludes an
integral root of the associated cubic. The same quadratic reduction
then applies to the rescaled discriminant 81 (4 t + 3). -/
theorem ramified_cofactor_mordell_reduction {k t w : ℕ} (hk : 0<k)
    (hc : t.Coprime (k^2-k+1)) (hw : k^2-k+1+t=9*w^3) :
    (∀ n : ℤ, n^3-27*(w:ℤ)*n+9*(2*(k:ℤ)-1)≠0) ∧
    ∃ A B C f g : ℤ, 0<A ∧ -A≤B ∧ B<A ∧ A≤C ∧ 3*A^2≤81*(4*(t:ℤ)+3) ∧
      4*A*C-B^2=81*(4*(t:ℤ)+3) ∧ f≠0 ∧ g^2+81*(4*(t:ℤ)+3)*f^2=4*A^3 := by
  have hs3 : ¬3∣k^2-k+1 := by
    intro h
    have hst : 3∣k^2-k+1+t := ⟨3*w^3,by rw [hw]; ring⟩
    have ht := (Nat.dvd_add_iff_right h).mpr hst
    exact Nat.prime_three.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ht h)
  have hk3 : k%3≠2 := by
    intro h
    apply hs3
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)]
    have hz : (k:ZMod 3)=2 := (ZMod.val_injective 3) (by rw [ZMod.val_natCast]; exact h.trans (by decide))
    rw [hz]
    decide
  have noRoot (n : ℤ) (hn : 9*(2*(k:ℤ)-1)=27*(w:ℤ)*n-n^3) : False := by
    have h3 : (3:ℤ)∣n^3 := ⟨9*(w:ℤ)*n-3*(2*(k:ℤ)-1),by linear_combination hn⟩
    obtain ⟨j,rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3
    have hz : (3:ℤ)∣2*(k:ℤ)-1 := ⟨3*(w:ℤ)*j-j^3,by norm_num at hn; nlinarith only [hn]⟩
    omega
  let K := 9*k-4
  have hKZ : (K:ℤ)=9*(k:ℤ)-4 := by simp [K,Nat.cast_sub (by omega : 4≤9*k)]
  have hh := congrArg (fun a : ℕ => (a:ℤ)) hw
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hh
  have hK : K^2-K+1+(81*t+60)=(9*w)^3 := by
    have hZ : ((K^2-K+1+(81*t+60):ℕ):ℤ)=(((9*w)^3:ℕ):ℤ) := by
      push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) K)]
      rw [hKZ]
      linear_combination 81*hh
    exact_mod_cast hZ
  have hres := cofactor_mordell_alternatives hK
  have hdisc : 4*((81*t+60:ℕ):ℤ)+3=81*(4*(t:ℤ)+3) := by push_cast; ring
  have hZ : 2*(K:ℤ)-1=9*(2*(k:ℤ)-1) := by rw [hKZ]; ring
  rw [hdisc,hZ] at hres
  refine ⟨fun n hn => noRoot n (by linear_combination hn),?_⟩
  rcases hres with ⟨n,hn,_⟩|h
  · push_cast at hn
    exact (noRoot n (by linear_combination hn)).elim
  · exact h

set_option maxRecDepth 10000 in
/-- On the elliptic curve arising from t=5, a positive linear
parameter a must have a prime divisor one modulo three. In its absence,
 gcd(a,w²+2w+4) divides 12, so 12(w-2)=a j. The resulting identity
 gives j<36 and j=110 modulo 125. -/
theorem five_cofactor_linear_parameter {a w : ℕ} (ha : 0<a)
    (hw : w^3+15*a=25*a^2+8) : ∃ p : ℕ, p.Prime ∧ p∣a ∧ p%3=1 := by
  by_contra hn
  have hw2 : 2<w := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    nlinarith only [hw,hh,ha,Nat.le_self_pow (by decide : 2≠0) a]
  let u := w-2
  let F := w^2+2*w+4
  have hu : u+2=w := by dsimp [u]; omega
  have hprod : a∣u*F := by
    have H : u*F+8=w^3 := by dsimp [F]; rw [←hu]; ring
    have hE : u*F+15*a=25*a^2 := by omega
    exact (Nat.dvd_add_iff_left (dvd_mul_left a 15)).mpr (hE ▸ ⟨25*a,by ring⟩)
  let g := Nat.gcd a F
  have hga : g∣a := Nat.gcd_dvd_left _ _
  have hgF : g∣F := Nat.gcd_dvd_right _ _
  have hg : g≠0 := (Nat.gcd_pos_of_pos_left F ha).ne'
  have h8 : ¬8∣F := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ 8).mpr h
    dsimp [F] at hh
    push_cast at hh
    exact (by decide : ∀ z : ZMod 8, z^2+2*z+4≠0) w hh
  have h9 : ¬9∣F := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ 9).mpr h
    dsimp [F] at hh
    push_cast at hh
    exact (by decide : ∀ z : ZMod 9, z^2+2*z+4≠0) w hh
  have hG : g∣12 := by
    apply (Nat.factorization_prime_le_iff_dvd hg (by decide)).mp
    intro p hp
    by_cases hpg : p∣g
    · by_cases hp2 : p=2
      · subst p
        have H : g.factorization 2<3 := by
          by_contra! h
          exact h8 (((Nat.prime_two.pow_dvd_iff_le_factorization hg).mpr h).trans hgF)
        have h12 : 2≤(12:ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2^2∣12)
        omega
      by_cases hp3 : p=3
      · subst p
        have H : g.factorization 3<2 := by
          by_contra! h
          exact h9 (((Nat.prime_three.pow_dvd_iff_le_factorization hg).mpr h).trans hgF)
        have h12 : 1≤(12:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 3^1∣12)
        omega
      exfalso
      let : Fact p.Prime := ⟨hp⟩
      have ht : (2:ZMod p)≠0 := fun h => hp2 (((Nat.dvd_prime Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h)).resolve_left hp.ne_one)
      let r : ZMod p := -(w:ZMod p)/2
      apply hn ⟨p,hp,hpg.trans hga,quadratic_prime_mod_three (x:=r.val) hp hp3 ?_⟩
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) r.val)]
      rw [ZMod.natCast_zmod_val]
      have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (hpg.trans hgF)
      dsimp [F] at hh
      push_cast at hh
      dsimp [r]
      field_simp [ht]
      linear_combination hh
    · simp [Nat.factorization_eq_zero_of_not_dvd hpg]
  have hau : a∣12*u := by
    have H := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hprod
    exact H.trans (by simpa [mul_comm] using Nat.mul_dvd_mul (Nat.gcd_dvd_right a u) hG)
  obtain ⟨j,hj⟩ := hau
  have hW : 12*w=24+a*j := by rw [←hj]; omega
  have hEq : a^2*j^3+72*a*j^2+1728*j+25920=43200*a := by
    apply Nat.eq_of_mul_eq_mul_left ha
    have H : (24+a*j)^3+25920*a=43200*a^2+13824 := by rw [←hW]; linear_combination 1728*hw
    linear_combination H
  have hj36 : j<36 := by
    by_contra! h
    have H := Nat.mul_le_mul (Nat.le_self_pow (by decide : 2≠0) a) (Nat.pow_le_pow_left h 3)
    nlinarith only [H,hEq,ha,Nat.zero_le (72*a*j^2),Nat.zero_le (1728*j)]
  have hZ := congrArg (fun b : ℕ => (b:ZMod 125)) hEq
  push_cast at hZ
  have localTest : ∀ A J : ZMod 125, A^2*J^3+72*A*J^2+1728*J+25920=43200*A →
      J.val=110 := by decide +kernel
  have hJ := localTest a j hZ
  rw [ZMod.val_natCast] at hJ
  omega

/-- For the first remaining complementary divisor t=5, the original
witness gives two simultaneous cubic equations in a=(k+1)/5. -/
theorem cofactor_five_simultaneous_cubes {D k y : ℕ} (hD : 0<D) (hkt : k^3+1=D*5)
    (he : (D+k)^3+1=D*y^3) : ∃ a w v : ℕ, 0<a ∧ k+1=5*a ∧ y=w*v ∧
      w^3+15*a=25*a^2+8 ∧ v^3+3*a=a^2*w^3+5*a^2+1 ∧
      ∃ p : ℕ, p.Prime ∧ p∣a ∧ p%3=1 := by
  have hcop : Nat.Coprime 5 (k^2-k+1) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    (fun h => by have H := quadratic_prime_mod_three (by decide : Nat.Prime 5) (by decide) h; omega)
  obtain ⟨a,ha⟩ := hcop.dvd_of_dvd_mul_right
    (show 5∣(k+1)*(k^2-k+1) by rw [←cubic_factor k,hkt]; exact dvd_mul_left _ _)
  have ha0 : 0<a := by omega
  obtain ⟨_,R,hR,hprod⟩ := cofactor_at_k_factorization hD hkt he
  rcases cofactor_split_cubes (g:=1) (by decide : 0<5) (Nat.coprime_add_self_right.mpr hcop)
    (by simpa only [one_mul] using hR) hprod with ⟨w,v,hw,hv,_⟩|⟨_,_,_,_,hr⟩
  · have hy : y=w*v := Nat.pow_left_injective (by decide : 3≠0)
      (Nat.eq_of_mul_eq_mul_left (by decide : 0<5^2) (calc
        5^2*y^3 = (k^2-k+1+5)*R := hprod.symm
        _ = _ := by rw [hw,hv]; ring))
    have hK : (k:ℤ)=5*(a:ℤ)-1 := by omega
    have hh := congrArg (fun b : ℕ => (b:ℤ)) hw
    push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hh
    rw [hK] at hh
    have hWZ : (w:ℤ)^3+15*a=25*(a:ℤ)^2+8 := by linear_combination -hh
    have hW : w^3+15*a=25*a^2+8 := by exact_mod_cast hWZ
    rw [hw,hv] at hR
    have hRZ := congrArg (fun b : ℕ => (b:ℤ)) hR
    push_cast at hRZ
    have hsum : (w:ℤ)^3+3*k=25*(a:ℤ)^2+5 := by rw [hK]; linear_combination hWZ
    rw [hsum] at hRZ
    have hV : (v:ℤ)^3+3*a=(a:ℤ)^2*(w:ℤ)^3+5*(a:ℤ)^2+1 := by
      nlinarith only [hRZ,hWZ]
    exact ⟨a,w,v,ha0,ha,hy,hW,by exact_mod_cast hV,five_cofactor_linear_parameter ha0 hW⟩
  · norm_num at hr

/-- A positive solution of the two equations at t=5 supplies x,y,k for
the accepted website proposition explicitly. -/
theorem solution_of_cofactor_five_cubes {a w v : ℕ} (ha : 0<a)
    (hw : w^3+15*a=25*a^2+8) (hv : v^3+3*a=a^2*w^3+5*a^2+1) :
    type_of% @OMA.S_mo_415350.main := by
  have hW : 5<w^3 := by nlinarith only [hw,ha,Nat.le_self_pow (by decide : 2≠0) a]
  have hw0 : 0<w := by by_contra! h; simp [show w=0 by omega] at hW
  have hv0 : 0<v := by
    by_contra! h
    simp [show v=0 by omega] at hv
    nlinarith only [hv,ha,Nat.le_self_pow (by decide : 2≠0) a,Nat.zero_le (a^2*w^3)]
  let x := a*w^3-1
  let k := 5*a-1
  have hxk : k<x := by
    have H := Nat.mul_lt_mul_of_pos_left hW ha
    dsimp [k,x]; omega
  have hxZ : (x:ℤ)=(a:ℤ)*w^3-1 := by
    have hpos := Nat.mul_pos ha (pow_pos hw0 3)
    simp [x,Nat.cast_sub (by omega : 1≤a*w^3)]
  have hkZ : (k:ℤ)=5*(a:ℤ)-1 := by simp [k,Nat.cast_sub (by omega : 1≤5*a)]
  have hWZ : (w:ℤ)^3+15*a=25*(a:ℤ)^2+8 := by exact_mod_cast hw
  have hVZ : (v:ℤ)^3=(a:ℤ)^2*w^3+5*(a:ℤ)^2+1-3*a := by
    have H := congrArg (fun b : ℕ => (b:ℤ)) hv
    push_cast at H; linarith only [H]
  refine ⟨x,w*v,k,by omega,Nat.mul_pos hw0 hv0,by dsimp [k]; omega,hxk,?_⟩
  have H : ((x^3+1:ℕ):ℤ)=(((x-k)*(w*v)^3:ℕ):ℤ) := by
    push_cast [Nat.cast_sub hxk.le]
    rw [hxZ,hkZ,mul_pow,hVZ]
    linear_combination -(a:ℤ)*w^3*hWZ
  exact_mod_cast H

/-- The factor shared by 6 and k²-k+1 must be exactly 3. The two
normalized factors then violate the restrictions at three and nine. -/
theorem cofactor_six_impossible {D k y : ℕ} (hD : 0<D) (hk : k^3+1=D*6)
    (he : (D+k)^3+1=D*y^3) : False := by
  let s := k^2-k+1
  have h9 : s%9=3 := by
    have hK := congrArg (fun b : ℕ => (b:ZMod 9)) hk
    push_cast at hK
    have table : ∀ K M : ZMod 9, K^3+1=M*6 → (K^2-K+1).val=3 := by decide
    have hcast : (s:ZMod 9)=(k:ZMod 9)^2-k+1 := by
      simp [s,Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)]
    calc s%9 = (s:ZMod 9).val := (ZMod.val_natCast _ _).symm
         _ = 3 := by rw [hcast]; exact table k D hK
  have hs2 : ¬2∣s := by
    intro h
    have H := quadratic_prime_mod_three Nat.prime_two (by decide) h
    omega
  have hg : Nat.gcd 6 s=3 := by
    rw [Nat.gcd_rec,show s%6=3 by omega]
    decide
  obtain ⟨_,_,_,_,hs⟩ := normalized_cofactor_split hD hk he
  change (∃ w v : ℕ, s/Nat.gcd 6 s+6/Nat.gcd 6 s=w^3 ∧ ¬3∣w ∧ y=w*v) ∨
    (∃ w v : ℕ, s/Nat.gcd 6 s+6/Nat.gcd 6 s=9*w^3 ∧ y=3*w*v ∧
      (6/Nat.gcd 6 s%9=1 ∨ 6/Nat.gcd 6 s%9=8)) at hs
  rw [hg] at hs
  rcases hs with ⟨w,_,hw,hw3,_⟩|⟨_,_,_,_,hr⟩
  · have hd : 3∣w^3 := hw ▸ (by omega : 3∣s/3+6/3)
    exact hw3 (Nat.prime_three.dvd_of_dvd_pow hd)
  · norm_num at hr

/-- At t=5 a witness yields a point with Y=40 a-12 on Y²=X³-368.
The ordinate list in the Bennett–Ghadermarzi tables (negative twists,
first file, page 2) is an explicit hypothesis. Its incompatibility
with the witness is checked in Lean. -/
theorem cofactor_five_impossible_of_mordell_368
    (table : ∀ X Y : ℕ, Y^2+368=X^3 → Y∈({12,19,116,180,332,29004,47577}:Finset ℕ))
    {D k y : ℕ} (hD : 0<D) (hk : k^3+1=D*5) (he : (D+k)^3+1=D*y^3) : False := by
  obtain ⟨a,w,_,ha,_,_,hW,_,_⟩ := cofactor_five_simultaneous_cubes hD hk he
  let B := 5*a-2
  have hB : B+2=5*a := by dsimp [B]; omega
  have hcurve : B^2+B+6=w^3 := by
    have H : (B:ℤ)=5*(a:ℤ)-2 := by omega
    have hZ : (w:ℤ)^3+15*a=25*(a:ℤ)^2+8 := by exact_mod_cast hW
    exact_mod_cast (show (B:ℤ)^2+B+6=(w:ℤ)^3 by rw [H]; linear_combination -hZ)
  have ht := table (4*w) (8*B+4) (by linear_combination 64*hcurve)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  omega

/-- Every complementary-divisor branch maps to a positive integral point
on a Mordell curve whose parameter is -16 (c g)² (4 t+3). Here g is the
exact common divisor and c is one or nine. This map is valid at every
height, including when t shares primes with the quadratic factor. -/
theorem normalized_cofactor_mordell_point {D k t y : ℕ} (hD : 0<D) (hk : 0<k)
    (hkt : k^3+1=D*t) (he : (D+k)^3+1=D*y^3) :
    ∃ g c w : ℕ, g=Nat.gcd t (k^2-k+1) ∧ g∣t ∧ 0<g ∧
      (c=1 ∨ (c=9 ∧ (t/g%9=1 ∨ t/g%9=8))) ∧
      k^2-k+1+t=c*g*w^3 ∧
      (4*(c*g)*(2*k-1))^2+16*(c*g)^2*(4*t+3)=(4*(c*g)*w)^3 := by
  let s := k^2-k+1
  let g := Nat.gcd t s
  have ht : 0<t := by by_contra! h; simp [show t=0 by omega] at hkt
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ht
  have hgt : g*(t/g)=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgs : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hsum : s+t=g*(s/g+t/g) := by rw [mul_add,hgs,hgt]
  obtain ⟨_,_,_,_,hs⟩ := normalized_cofactor_split hD hkt he
  have hbranch : ∃ c w : ℕ, (c=1 ∨ (c=9 ∧ (t/g%9=1 ∨ t/g%9=8))) ∧ s+t=c*g*w^3 := by
    rcases hs with ⟨w,_,hw,_,_⟩|⟨w,_,hw,_,hr⟩
    · exact ⟨1,w,Or.inl rfl,by rw [hsum,hw]; ring⟩
    · exact ⟨9,w,Or.inr ⟨rfl,hr⟩,by rw [hsum,hw]; ring⟩
  obtain ⟨c,w,hc,hw⟩ := hbranch
  refine ⟨g,c,w,rfl,Nat.gcd_dvd_left _ _,hg,hc,hw,?_⟩
  have hZ := congrArg (fun b : ℕ => (b:ℤ)) hw
  dsimp [s] at hZ
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2≠0) k)] at hZ
  have HH : (((4*(c*g)*(2*k-1))^2+16*(c*g)^2*(4*t+3):ℕ):ℤ)=(((4*(c*g)*w)^3:ℕ):ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1≤2*k)]
    linear_combination 64*((c:ℤ)*g)^2*hZ
  exact_mod_cast HH

end MO415350
