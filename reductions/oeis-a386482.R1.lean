import OMAStatements.S_oeis_a386482

/-!
# A386482, a reduction of coverage to two odd cases

The proof establishes coverage of every positive even integer. For odd primes,
occurrence is equivalent to an upward step from a multiple of the prime.
Once this is known for the primes, their triples also occur.

For an occurring odd prime power q^e with e at least two, the greedy rule
forces the preceding odd multiple q^e - 2q. For an odd multiple k of fifteen,
occurrence of k + 6 forces occurrence of k. The latter implication uses
the order of visits to even values when the immediate descent skips k.
These two rules remove the corresponding families from the composite step.
-/

namespace OMA.R_oeis_a386482_R1

open OMA.S_oeis_a386482

private theorem next_fresh {L : List ℕ} (hp : 2 ≤ L.getLastD 0) :
    2 ≤ next L ∧ next L ∉ L := by
  classical
  unfold next
  split_ifs with h
  · have hm : (below L).sup id ∈ below L := by
      simpa using (Finset.sup_mem_of_nonempty (f := id) h)
    obtain ⟨_, _, hnew, hg⟩ := Finset.mem_filter.mp hm
    exact ⟨le_trans hg (Nat.gcd_le_left _ (by omega)), hnew⟩
  · let p := L.getLastD 0
    let k := (L.sum + 2) * p
    have hp' : 2 ≤ p := hp
    have hpk : p < k :=
      calc p < 2 * p := by omega
           _ ≤ k := Nat.mul_le_mul_right p (by omega)
    have hsum : L.sum < k := by
      calc L.sum < (L.sum + 2) * 1 := by simp
           _ ≤ k := Nat.mul_le_mul_left _ (by omega)
    have hset : {v : ℕ | p < v ∧ v ∉ L ∧ 1 < v.gcd p}.Nonempty := by
      refine ⟨k, hpk, fun hk => (not_lt_of_ge (List.le_sum_of_mem hk)) hsum, ?_⟩
      simpa [k] using (show 1 < p from hp')
    have hs := Nat.sInf_mem hset
    exact ⟨le_trans hp hs.1.le, hs.2.1⟩

private theorem history_wellformed (n : ℕ) :
    2 ≤ (terms n).getLastD 0 ∧ (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hb, hf⟩ := next_fresh ih.1
    exact ⟨by simpa only [terms, List.getLastD_concat] using hb,
      by simpa [terms, List.nodup_append, ih.2] using
           (show ∀ x ∈ terms n, x ≠ next (terms n) from fun x hx he => hf (he ▸ hx))⟩

private theorem history_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem history_covered {B : ℕ} (hB : 2 ≤ B)
    (h : ∀ n, (terms n).getLastD 0 ≤ B) (n : ℕ) : ∀ x ∈ terms n, x ≤ B := by
  induction n with
  | zero => simpa [terms] using (show 1 ≤ B ∧ 2 ≤ B by omega)
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih _ hx
    · obtain rfl := List.mem_singleton.mp hx
      simpa only [terms, List.getLastD_concat] using h (n+1)

private theorem unbounded_last (B : ℕ) (hB : 2 ≤ B) :
    ∃ n, B < (terms n).getLastD 0 := by
  by_contra! h
  have hsub : (terms B).toFinset ⊆ Finset.range (B+1) := by
    intro x hx
    exact Finset.mem_range.mpr (by
      have := history_covered hB h B x (List.mem_toFinset.mp hx)
      omega)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (history_wellformed B).2, history_length,
    Finset.card_range] at hc
  omega

private theorem occurs_of_mem {x n : ℕ} (hx : x ∈ terms n) :
    ∃ i, 1 ≤ i ∧ a i = x := by
  induction n with
  | zero =>
    simp [terms] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  | succ n ih =>
    rcases List.mem_append.mp hx with h | h
    · exact ih h
    · obtain rfl := List.mem_singleton.mp h
      refine ⟨n+3, by omega, ?_⟩
      change ((terms (n+1) ++ [next (terms (n+1))]).getD (n+2) 0) = _
      rw [List.getD_append _ _ _ _ (by rw [history_length]; omega)]
      change (terms n ++ [next (terms n)]).getD (n+2) 0 = _
      rw [List.getD_append_right _ _ _ _ (by rw [history_length]), history_length]
      simp

private theorem next_even_pred {L : List ℕ} {j : ℕ} (hj : 0 < j)
    (hx : L.getLastD 0 = 2 * (j + 1)) (hfresh : 2 * j ∉ L) :
    next L = 2 * j := by
  have hm : 2 * j ∈ below L := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx, Nat.gcd_mul_left,
      Nat.gcd_self_add_right, Nat.gcd_one_right, mul_one]
    exact ⟨by omega, by omega, hfresh, by decide⟩
  rw [next, if_pos ⟨_, hm⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hm)
  apply Finset.sup_le
  intro k hk
  simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hk
  have hne : k + 1 ≠ 2 * (j + 1) := by
    intro he
    rw [← he, Nat.gcd_self_add_right, Nat.gcd_one_right] at hk
    omega
  change k ≤ 2 * j
  omega

private theorem even_gap_current {n u v : ℕ} (hv : 0 < v) (hvu : v < u)
    (hu : 2*u ∈ terms n) (hmiss : 2*v ∉ terms n) :
    ∃ c : ℕ, (terms n).getLastD 0 = 2*c ∧ v < c ∧ c ≤ u := by
  induction n generalizing u with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hu
    omega
  | succ n ih =>
    have hmiss' : 2*v ∉ terms n :=
      fun h => hmiss (List.mem_append.mpr (.inl h))
    have hnew : 2*v ≠ next (terms n) :=
      fun h => hmiss (List.mem_append.mpr (.inr (List.mem_singleton.mpr h)))
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨c, hc, hvc, hcu⟩ := ih hvu hu hmiss'
      have hpred : 2*(c-1) ∉ terms n := by
        intro hp
        by_cases heq : c-1 = v
        · exact hmiss' (heq ▸ hp)
        · obtain ⟨d, hd, _, hdc⟩ := ih (show v < c-1 by omega) hp hmiss'
          omega
      have hnext := next_even_pred (show 0 < c-1 by omega)
        (show (terms n).getLastD 0 = 2*(c-1+1) by omega) hpred
      exact ⟨c-1, by simpa only [terms, List.getLastD_concat] using hnext,
        by omega, by omega⟩
    · exact ⟨u, by simpa only [terms, List.getLastD_concat] using
          (List.mem_singleton.mp hu).symm, hvu, le_rfl⟩

private theorem even_prefix_at_odd {n u v : ℕ} (ho : Odd ((terms n).getLastD 0))
    (hu : u ∈ terms n) (heu : Even u) (hev : Even v) (hv : 0 < v) (hvu : v ≤ u) :
    v ∈ terms n := by
  obtain ⟨i, hi⟩ := heu
  obtain ⟨j, hj⟩ := hev
  by_contra hmiss
  have hlt : j < i := by
    by_contra! h
    have he : u = v := by omega
    exact hmiss (he ▸ hu)
  obtain ⟨c, hc, _, _⟩ := even_gap_current (show 0 < j by omega) hlt
    (show 2*i ∈ terms n by simpa only [two_mul, ← hi] using hu)
    (show 2*j ∉ terms n by simpa only [two_mul, ← hj] using hmiss)
  exact (Nat.not_even_iff_odd.mpr ho) ⟨c, by omega⟩

private theorem even_pred_occurs {j n : ℕ} (hj : 0 < j) (h : 2 * (j + 1) ∈ terms n) :
    ∃ m, 2 * j ∈ terms m := by
  induction n with
  | zero =>
    simp [terms] at h
    omega
  | succ n ih =>
    rw [terms, List.mem_append] at h
    rcases h with h | h
    · exact ih h
    · simp only [List.mem_singleton] at h
      by_cases hold : 2 * j ∈ terms (n + 1)
      · exact ⟨_, hold⟩
      · have hlast : (terms (n + 1)).getLastD 0 = 2 * (j + 1) := by
          simpa [terms] using h.symm
        have hnext := next_even_pred hj hlast hold
        exact ⟨n + 2, List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm))⟩

private theorem even_descent {i j n : ℕ} (hi : 0 < i) (hij : i ≤ j) (h : 2 * j ∈ terms n) :
    ∃ m, 2 * i ∈ terms m := by
  induction j, hij using Nat.le_induction generalizing n with
  | base => exact ⟨_, h⟩
  | succ j hij ih =>
    obtain ⟨m, hm⟩ := even_pred_occurs (by omega : 0 < j) h
    exact ih hm

private theorem odd_next_large (L : List ℕ) (B : ℕ)
    (hbound : ∀ k ∈ L, Even k → k ≤ B)
    (hodd : Odd (L.getLastD 0)) (hlarge : 2 * (B + 2) < L.getLastD 0) :
    B < next L ∧ Even (next L) := by
  let x := L.getLastD 0
  change Odd x at hodd
  change 2 * (B + 2) < x at hlarge
  have mem_below (k : ℕ) : k ∈ below L ↔
      k < x ∧ 0 < k ∧ k ∉ L ∧ 1 < k.gcd x := by simp [below, x]
  have unused {k : ℕ} (hk : B < k) (he : Even k) : k ∉ L :=
    fun h => (Nat.not_le_of_gt hk) (hbound k h he)
  by_cases hp : x.Prime
  · have div_of_gcd {k : ℕ} (hg : 1 < k.gcd x) : x ∣ k := by
      have h := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right k x)
      have he : k.gcd x = x := h.resolve_left (by omega)
      simpa only [he] using Nat.gcd_dvd_left k x
    have hnone : ¬ (below L).Nonempty := by
      rintro ⟨k, hk⟩
      obtain ⟨hlt, hpos, _, hg⟩ := (mem_below k).mp hk
      exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hpos (div_of_gcd hg))
    have he : Even (2 * x) := ⟨x, by omega⟩
    have hd : x ∣ 2 * x := ⟨2, by omega⟩
    let S := {k : ℕ | x < k ∧ k ∉ L ∧ 1 < k.gcd x}
    have hmem : 2 * x ∈ S := by
      refine ⟨by omega, unused (by omega) he, ?_⟩
      simpa only [Nat.gcd_eq_right hd] using (show 1 < x by omega)
    have hm : sInf S = 2 * x := by
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨_, hmem⟩
      intro k hk
      obtain ⟨hgt, _, hg⟩ := hk
      have hd' := Nat.dvd_sub (div_of_gcd hg) (dvd_refl x)
      have := Nat.le_of_dvd (show 0 < k - x by omega) hd'
      omega
    rw [next, if_neg hnone]
    change B < sInf S ∧ Even (sInf S)
    rw [hm]
    exact ⟨by omega, he⟩
  · let d := x.minFac
    have hd : d ∣ x := Nat.minFac_dvd _
    have htwo : 2 ≤ d := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
    have hsq : d * d ≤ x := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hdouble : 2 * d ≤ x := (Nat.mul_le_mul_right d htwo).trans hsq
    have hdodd : Odd d := by
      by_contra h
      have hdEven : Even d := Nat.not_odd_iff_even.mp h
      have he : Even x := by
        obtain ⟨v, hv⟩ := hd
        rw [hv]
        exact hdEven.mul_right v
      exact (Nat.not_even_iff_odd.mpr hodd) he
    have he : Even (x-d) := by
      obtain ⟨u, hu⟩ := hodd
      obtain ⟨v, hv⟩ := hdodd
      exact ⟨u - v, by omega⟩
    have hgt : B < x-d := by omega
    have hgc : 1 < (x-d).gcd x := by
      have ha := Nat.dvd_sub hd (dvd_refl d)
      have hb := Nat.dvd_gcd ha hd
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (x-d) (show 0 < x by omega)) hb
      omega
    have hmem : x-d ∈ below L := (mem_below _).mpr
      ⟨by omega, by omega, unused hgt he, hgc⟩
    have hm : (below L).sup id = x-d := by
      apply le_antisymm _ (Finset.le_sup (f := id) hmem)
      apply Finset.sup_le
      intro k hk
      obtain ⟨hlt, _, _, hg⟩ := (mem_below k).mp hk
      have hl : d ≤ k.gcd x := Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right k x)
      have hdiv := Nat.dvd_sub (Nat.gcd_dvd_right k x) (Nat.gcd_dvd_left k x)
      have := Nat.le_of_dvd (show 0 < x-k by omega) hdiv
      change k ≤ x - d
      omega
    rw [next, if_pos ⟨_, hmem⟩, hm]
    exact ⟨hgt, he⟩

private theorem last_mem_history (n : ℕ) : (terms n).getLastD 0 ∈ terms n := by
  cases n with
  | zero => decide
  | succ n => simp [terms]

/-- Every positive even integer occurs in the sequence defined in OEIS A386482. -/
theorem all_positive_evens_occur (k : ℕ) (hk : 0 < k) (he : Even k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  obtain ⟨i, rfl⟩ := he
  have hbig (B : ℕ) : ∃ n x, x ∈ terms n ∧ B < x ∧ Even x := by
    by_contra! h
    obtain ⟨n, hn⟩ := unbounded_last (2 * (B+2)) (by omega)
    have hbnd (t : ℕ) : ∀ x ∈ terms t, Even x → x ≤ B := by
      intro x hx he
      by_contra! hgt
      exact h t x hx hgt he
    have hodd : Odd ((terms n).getLastD 0) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      have := hbnd n _ (last_mem_history n) he
      omega
    obtain ⟨hlt, hev⟩ := odd_next_large _ B (hbnd n) hodd hn
    exact h (n+1) _ (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))) hlt hev
  obtain ⟨n, _, hm, hj, j, rfl⟩ := hbig (2*i)
  obtain ⟨t, ht⟩ := even_descent (j := j) (i := i) (by omega) (by omega)
    (by simpa only [two_mul] using hm)
  exact occurs_of_mem (by simpa only [two_mul] using ht)

private theorem mem_history_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) :
    x ∈ terms n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact List.mem_append.mpr (.inl ih)

private theorem mem_history_index {x n : ℕ} (h : x ∈ terms n) :
    x = 1 ∨ ∃ j ≤ n, (terms j).getLastD 0 = x := by
  induction n with
  | zero =>
    simp [terms] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rcases List.mem_append.mp h with h | h
    · rcases ih h with h | ⟨j, hj, he⟩
      · exact .inl h
      · exact .inr ⟨j, by omega, he⟩
    · exact .inr ⟨n+1, le_rfl, by simpa only [terms, List.getLastD_concat] using
        (List.mem_singleton.mp h).symm⟩

private theorem prime_divides_of_gcd {p k : ℕ} (hp : p.Prime) (h : 1 < k.gcd p) :
    p ∣ k := by
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right k p)
  have he : k.gcd p = p := hd.resolve_left (by omega)
  simpa only [he] using Nat.gcd_dvd_left k p

private theorem below_of_next_prime {L : List ℕ} {p : ℕ} (hp : p.Prime)
    (hx : 2 ≤ L.getLastD 0) (hnext : next L = p) : p ∈ below L := by
  let x := L.getLastD 0
  change 2 ≤ x at hx
  have hpos := hp.pos
  by_cases h : (below L).Nonempty
  · rw [next, if_pos h] at hnext
    exact hnext ▸ (by simpa using Finset.sup_mem_of_nonempty (f := id) h)
  · rw [next, if_neg h] at hnext
    let S := {k : ℕ | x < k ∧ k ∉ L ∧ 1 < k.gcd x}
    change sInf S = p at hnext
    have hS : S.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty.mp h0, Nat.sInf_empty] at hnext
      omega
    have hpm : p ∈ S := hnext ▸ Nat.sInf_mem hS
    obtain ⟨hxp, _, hg⟩ := hpm
    have hd : p ∣ x := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm] using hg)
    have := Nat.le_of_dvd (by omega : 0 < x) hd
    omega

private theorem double_used_before_prime {L : List ℕ} {p : ℕ} (hp : p.Prime)
    (hx : 2 ≤ L.getLastD 0) (hm : L.getLastD 0 ∈ L) (hnext : next L = p) :
    2*p ∈ L := by
  let x := L.getLastD 0
  change 2 ≤ x at hx
  change x ∈ L at hm
  have hpos := hp.pos
  have hpm := below_of_next_prime hp hx hnext
  rw [next, if_pos ⟨p, hpm⟩] at hnext
  obtain ⟨hrange, _, _, hg⟩ := Finset.mem_filter.mp hpm
  have hpx := Finset.mem_range.mp hrange
  change p < x at hpx
  have hd : p ∣ x := prime_divides_of_gcd hp (by simpa [x, Nat.gcd_comm] using hg)
  have hdiff := Nat.le_of_dvd (by omega : 0 < x-p) (Nat.dvd_sub hd (dvd_refl p))
  by_cases he : 2*p = x
  · exact he ▸ hm
  by_contra hfree
  have hg' : 1 < (2*p).gcd x := hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd (dvd_mul_left p 2) hd))
  have hm' : 2*p ∈ below L := by
    simp only [below, Finset.mem_filter, Finset.mem_range]
    exact ⟨by change 2*p < x; omega, by omega, hfree, hg'⟩
  have hle := Finset.le_sup (f := id) hm'
  change 2*p ≤ (below L).sup id at hle
  omega

private theorem next_triple_prime {L : List ℕ} {p : ℕ} (hp : p.Prime)
    (hlast : L.getLastD 0 = p) (hd : 2*p ∈ L) (hf : 3*p ∉ L) :
    next L = 3*p := by
  have hpos := hp.pos
  have hnone : ¬ (below L).Nonempty := by
    rintro ⟨k, hk⟩
    simp only [below, Finset.mem_filter, Finset.mem_range, hlast] at hk
    exact (Nat.not_le_of_gt hk.1) (Nat.le_of_dvd hk.2.1 (prime_divides_of_gcd hp hk.2.2.2))
  rw [next, if_neg hnone, hlast]
  let S := {k : ℕ | p < k ∧ k ∉ L ∧ 1 < k.gcd p}
  have hm : 3*p ∈ S := ⟨by omega, hf, by simpa using hp.one_lt⟩
  apply le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_,hm⟩ ?_)
  intro k hk
  obtain ⟨hpk, hfree, hg⟩ := hk
  have hdiv := prime_divides_of_gcd hp hg
  have h2 := Nat.le_of_dvd (by omega : 0 < k-p) (Nat.dvd_sub hdiv (dvd_refl p))
  have hne : k ≠ 2*p := fun h => hfree (h ▸ hd)
  have h3 := Nat.le_of_dvd (by omega : 0 < k-2*p) (Nat.dvd_sub hdiv (dvd_mul_left p 2))
  omega

/-- Whenever an odd prime occurs in A386482, its triple also occurs. -/
theorem triple_of_odd_prime_occurs {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hocc : ∃ n : ℕ, 1 ≤ n ∧ a n = p) : ∃ n : ℕ, 1 ≤ n ∧ a n = 3*p := by
  have hhist (n : ℕ) (hm : p ∈ terms n) : ∃ n : ℕ, 1 ≤ n ∧ a n = 3*p := by
    induction n with
    | zero =>
      simp [terms] at hm
      obtain ⟨d, hd⟩ := hodd
      have := hp.one_lt
      omega
    | succ n ih =>
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hm
      · have he := (List.mem_singleton.mp hm).symm
        have hd := double_used_before_prime hp (history_wellformed n).1 (last_mem_history n) he
        by_cases hf : 3*p ∈ terms (n+1)
        · exact occurs_of_mem hf
        · have hx : (terms (n+1)).getLastD 0 = p := by simpa only [terms, List.getLastD_concat] using he
          have ht := next_triple_prime hp hx (List.mem_append.mpr (.inl hd)) hf
          apply occurs_of_mem (n := n+2)
          exact List.mem_append.mpr (.inr (List.mem_singleton.mpr ht.symm))
  obtain ⟨n, _, hn⟩ := hocc
  apply hhist (n-1)
  rw [← hn]
  have hi : n-1 < (terms (n-1)).length := by rw [history_length]; omega
  simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

private theorem mem_before_upward_step (n k : ℕ) (hk : 0 < k)
    (hg : 1 < k.gcd ((terms n).getLastD 0))
    (hup : (terms n).getLastD 0 < next (terms n)) (hlt : k < next (terms n)) :
    k ∈ terms n := by
  let L := terms n
  let x := L.getLastD 0
  change x < next L at hup
  change 1 < k.gcd x at hg
  change k < next L at hlt
  have hempty : ¬(below L).Nonempty := by
    intro h
    have hs : (below L).sup id ≤ x := by
      apply Finset.sup_le
      intro y hy
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hy).1).le
    rw [next, if_pos h] at hup
    omega
  by_contra hfree
  rcases lt_trichotomy k x with h | rfl | h
  · exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hk, hfree, hg⟩⟩
  · exact hfree (last_mem_history n)
  · rw [next, if_neg hempty] at hlt
    exact hlt.not_ge (Nat.sInf_le ⟨h, hfree, hg⟩)

private theorem mem_of_upward_step (n k : ℕ) (hk : 0 < k)
    (hg : 1 < k.gcd ((terms n).getLastD 0))
    (hup : (terms n).getLastD 0 < next (terms n)) (hle : k ≤ next (terms n)) :
    k ∈ terms (n+1) := by
  rcases hle.lt_or_eq with hlt | he
  · exact mem_history_mono (Nat.le_succ n) (mem_before_upward_step n k hk hg hup hlt)
  · exact List.mem_append.mpr (.inr (List.mem_singleton.mpr he))

/-- An upward move has already accounted for every compatible positive value up to its endpoint. -/
theorem occurs_of_upward_step (n k : ℕ) (hk : 0 < k)
    (hg : 1 < k.gcd ((terms n).getLastD 0))
    (hup : (terms n).getLastD 0 < next (terms n)) (hle : k ≤ next (terms n)) :
    ∃ t, 1 ≤ t ∧ a t = k := occurs_of_mem (mem_of_upward_step n k hk hg hup hle)

private theorem powpred_direction {L : List ℕ} {x : ℕ} (hn : next L = x) (hp : 0 < x) :
    x ∈ below L ∨ (L.getLastD 0 < x ∧ 1 < x.gcd (L.getLastD 0)) := by
  by_cases h : (below L).Nonempty
  · rw [next, if_pos h] at hn
    exact .inl (hn ▸ (by simpa using Finset.sup_mem_of_nonempty (f := id) h))
  · rw [next, if_neg h] at hn
    let S := {k : ℕ | L.getLastD 0 < k ∧ k ∉ L ∧ 1 < k.gcd (L.getLastD 0)}
    change sInf S = x at hn
    have hS : S.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty.mp h0, Nat.sInf_empty] at hn
      omega
    have hx : x ∈ S := hn ▸ Nat.sInf_mem hS
    exact .inr ⟨hx.1, hx.2.2⟩

/-- A fixed prime occurs exactly when some multiple of it starts an upward move. -/
theorem prime_occurs_iff_upward_multiple {p : ℕ} (hp : p.Prime) :
    (∃ n, 1 ≤ n ∧ a n = p) ↔
      ∃ i, p ∣ (terms i).getLastD 0 ∧ (terms i).getLastD 0 < next (terms i) := by
  constructor
  · rintro ⟨n, _, ha⟩
    have hm : p ∈ terms (n-1) := by
      rw [← ha]
      have hi : n-1 < (terms (n-1)).length := by rw [history_length]; omega
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem _
    rcases mem_history_index hm with h | ⟨i, _, hi⟩
    · exact (hp.ne_one h).elim
    refine ⟨i, hi ▸ dvd_refl _, ?_⟩
    have hempty : ¬(below (terms i)).Nonempty := by
      rintro ⟨k, hk⟩
      simp only [below, Finset.mem_filter, Finset.mem_range, hi] at hk
      exact hk.1.not_ge (Nat.le_of_dvd hk.2.1 (prime_divides_of_gcd hp hk.2.2.2))
    let S := {k : ℕ | p < k ∧ k ∉ terms i ∧ 1 < k.gcd p}
    have hne : next (terms i) = sInf S := by rw [next, if_neg hempty, hi]
    have hpos := (next_fresh (history_wellformed i).1).1
    have hs : S.Nonempty := by
      by_contra hh
      rw [hne, Set.not_nonempty_iff_eq_empty.mp hh, Nat.sInf_empty] at hpos
      omega
    rw [hi, hne]
    exact (Nat.sInf_mem hs).1
  · rintro ⟨i, hd, hup⟩
    apply occurs_of_upward_step i p hp.pos _ hup
    · exact ((Nat.le_of_dvd (by have := (history_wellformed i).1; omega) hd).trans hup.le)
    · simpa only [Nat.gcd_eq_left hd] using hp.one_lt

private theorem three_next_cases (n t : ℕ) (hx : (terms n).getLastD 0 = 6*t+9)
    (hmiss : 6*t+3 ∉ terms n) :
    next (terms n) = 6*t+3 ∨ (next (terms n) = 6*t+6 ∧ 6*t+6 ∉ terms n) := by
  let L := terms n
  have candidate (v : ℕ) (hp : 0 < v) (hlt : v < 6*t+9) (hf : v ∉ L) (hdiv : 3 ∣ v) :
      v ∈ below L := by
    simp only [below, Finset.mem_filter, Finset.mem_range, L, hx]
    have hdx : 3 ∣ 6*t+9 := ⟨2*t+3, by omega⟩
    have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp) (Nat.dvd_gcd hdiv hdx)
    exact ⟨hlt, hp, hf, by omega⟩
  have hm := candidate (6*t+3) (by omega) (by omega) hmiss ⟨2*t+1, by omega⟩
  have hne : (below L).Nonempty := ⟨_,hm⟩
  let k := next L
  have hk : k ∈ below L := by
    simp only [k, next, if_pos hne]
    simpa using Finset.sup_mem_of_nonempty (f := id) hne
  have hbound {v : ℕ} (hv : v ∈ below L) : v ≤ k := by
    change v ≤ next L
    rw [next, if_pos hne]
    exact Finset.le_sup (f := id) hv
  have hlo := hbound hm
  obtain ⟨hhi, hp, hf, hg⟩ := (show k < 6*t+9 ∧ 0 < k ∧ k ∉ L ∧ 1 < k.gcd (6*t+9)
    by simpa only [below, Finset.mem_filter, Finset.mem_range, L, hx] using hk)
  change k = 6*t+3 ∨ k = 6*t+6 ∧ 6*t+6 ∉ L
  by_cases heq : k = 6*t+3
  · exact Or.inl heq
  have hgap1 : k+1 ≠ 6*t+9 := by
    intro h
    rw [← h, Nat.gcd_self_add_right, Nat.gcd_one_right] at hg
    omega
  rcases Nat.even_or_odd k with he | ho
  · have hle : k ≤ 6*t+6 := by obtain ⟨u, hu⟩ := he; omega
    have hfree : 6*t+6 ∉ L := by
      intro hm6
      apply hf
      apply even_prefix_at_odd (n := n) (u := 6*t+6)
      · rw [hx]; exact ⟨3*t+4, by omega⟩
      · exact hm6
      · exact ⟨3*t+3, by omega⟩
      · exact he
      · exact hp
      · exact hle
    have hb := hbound (candidate (6*t+6) (by omega) (by omega) hfree ⟨2*t+2, by omega⟩)
    exact .inr ⟨by omega, hfree⟩
  · have hgap2 : k+2 ≠ 6*t+9 := by
      intro h
      rw [← h, Nat.gcd_self_add_right, ho.coprime_two_right.gcd_eq_one] at hg
      omega
    have hcop4 : k.Coprime 4 := by simpa using ho.coprime_two_right.pow_right 2
    have hgap4 : k+4 ≠ 6*t+9 := by
      intro h
      rw [← h, Nat.gcd_self_add_right, hcop4.gcd_eq_one] at hg
      omega
    obtain ⟨u, hu⟩ := ho
    omega

private theorem even_witness_before_odd {n x : ℕ} (hn : next (terms n) = x)
    (ho : Odd x) (hx : 1 < x) :
    ∃ v ∈ terms n, Even v ∧ 2*x ≤ 3*v ∧ (x < (terms n).getLastD 0 → x < v) := by
  let z := (terms n).getLastD 0
  let d := x.gcd z
  have hz : 2 ≤ z := (history_wellformed n).1
  have dirs := powpred_direction hn (by omega)
  have hd : 1 < d := dirs.elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have dz : d ∣ z := Nat.gcd_dvd_right _ _
  have hod : Odd d := ho.of_dvd_nat dx
  have gcd_gt {v : ℕ} (dv : d ∣ v) : 1 < v.gcd z := hd.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd dv dz))
  rcases dirs with hdown | ⟨hup, _⟩
  · have hlt : x < z := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
    have hdiff := Nat.le_of_dvd (show 0 < z-x by omega) (Nat.dvd_sub dz dx)
    refine ⟨x+d, ?_, ho.add_odd hod, by omega, fun _ => by omega⟩
    by_cases h : x+d = z
    · exact h ▸ last_mem_history n
    by_contra hf
    have hw : x+d ∈ below (terms n) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by change x+d < z; omega), by omega, hf,
        gcd_gt (dvd_add dx (dvd_refl d))⟩
    have hle := Finset.le_sup (f := id) hw
    change x+d ≤ (below (terms n)).sup id at hle
    rw [next, if_pos ⟨_, hdown⟩] at hn
    omega
  · change z < x at hup
    have hdz := Nat.le_of_dvd (show 0 < z by omega) dz
    have dsub := Nat.dvd_sub dx (dvd_refl d)
    have hone := Nat.le_of_dvd (show 0 < x-d by omega) dsub
    have hne : x-d ≠ d := by
      intro he
      exact (Nat.not_even_iff_odd.mpr ho) ⟨d, by omega⟩
    have htwo := Nat.le_of_dvd (show 0 < (x-d)-d by omega) (Nat.dvd_sub dsub (dvd_refl d))
    have hev : Even (x-d) := by
      obtain ⟨u, hu⟩ := ho
      obtain ⟨v, hv⟩ := hod
      exact ⟨u-v, by omega⟩
    refine ⟨x-d, ?_, hev, by omega, fun h => (h.not_gt hup).elim⟩
    have hnone : ¬ (below (terms n)).Nonempty := by
      intro h
      have ht := Finset.sup_mem_of_nonempty (f := id) h
      have hm : (below (terms n)).sup id ∈ below (terms n) := by simpa using ht
      rw [next, if_pos h] at hn
      rw [hn] at hm
      exact hup.not_gt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    by_contra hf
    rcases lt_trichotomy (x-d) z with h | h | h
    · exact hnone ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr h, by omega, hf, gcd_gt dsub⟩⟩
    · exact hf (h ▸ last_mem_history n)
    · rw [next, if_neg hnone] at hn
      have hle : sInf {k : ℕ | z < k ∧ k ∉ terms n ∧ 1 < k.gcd z} ≤ x-d :=
        Nat.sInf_le ⟨h, hf, gcd_gt dsub⟩
      change sInf {k : ℕ | z < k ∧ k ∉ terms n ∧ 1 < k.gcd z} = x at hn
      omega

private theorem odd_has_large_even {n x : ℕ} (hm : x ∈ terms n) (ho : Odd x) (hx : 1 < x) :
    ∃ v ∈ terms n, Even v ∧ 2*x ≤ 3*v := by
  induction n with
  | zero => simp [terms] at hm; obtain ⟨u, hu⟩ := ho; omega
  | succ n ih =>
    have hprev : ∃ v ∈ terms n, Even v ∧ 2*x ≤ 3*v := by
      rcases List.mem_append.mp hm with hseen | hnew
      · exact ih hseen
      · obtain ⟨v, hv, he, hb, _⟩ := even_witness_before_odd (List.mem_singleton.mp hnew).symm ho hx
        exact ⟨v, hv, he, hb⟩
    obtain ⟨v, hv, he, hb⟩ := hprev
    exact ⟨v, mem_history_mono (Nat.le_succ n) hv, he, hb⟩

private theorem next_even_size {n k : ℕ}
    (hf : ∀ u ∈ terms n, Even u → u < k)
    (hg : ∀ u ∈ terms n, 2*u ≤ 3*k) : next (terms n) ≤ 3*k := by
  let t := (terms n).getLastD 0
  have ht : 2 ≤ t := (history_wellformed n).1
  have htbound : 2*t ≤ 3*k := hg t (last_mem_history n)
  by_cases h : (below (terms n)).Nonempty
  · rw [next, if_pos h]
    apply Finset.sup_le
    intro u hu
    have hlt : u < t := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    change u ≤ 3*k
    omega
  · let m := k / (2*t)
    let b := 2*t*m + 2*t
    have hpos : 0 < 2*t := by omega
    have hdiv : k % (2*t) + 2*t*m = k := Nat.mod_add_div k (2*t)
    have hmod := Nat.mod_lt k hpos
    have hkb : k < b := by dsimp [b]; omega
    have htb : t < b := by dsimp [b]; omega
    have hb : b ≤ 3*k := by
      by_cases hsmall : k < 2*t
      · have hm : m = 0 := Nat.div_eq_of_lt hsmall
        simpa [b, hm] using htbound
      · dsimp [b]
        omega
    have hd : t ∣ b := ⟨2*m+2, by dsimp [b]; ring⟩
    have he : Even b := ⟨t*m+t, by dsimp [b]; ring⟩
    rw [next, if_neg h]
    apply le_trans (Nat.sInf_le (m := b) ?_) hb
    refine ⟨htb, fun hmem => hkb.not_ge (hf b hmem he).le, ?_⟩
    change 1 < b.gcd t
    simpa only [Nat.gcd_eq_right hd] using (show 1 < t from ht)

private theorem history_card_bound {n B : ℕ} (hb : ∀ u ∈ terms n, u < B) : n+2 ≤ B := by
  have hsub : (terms n).toFinset ⊆ Finset.range B := by
    intro u hu
    exact Finset.mem_range.mpr (hb u (List.mem_toFinset.mp hu))
  have h := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup (history_wellformed n).2, history_length, Finset.card_range] at h

private theorem size_before_even {n k : ℕ} (hk : 2 ≤ k)
    (hs : ∀ v ∈ terms n, Even v → v < k) : ∀ u ∈ terms n, 2*u < 3*k := by
  intro u hu
  rcases Nat.even_or_odd u with he | ho
  · have := hs u hu he
    omega
  · by_cases hsmall : 1 < u
    · obtain ⟨v, hv, hev, hb⟩ := odd_has_large_even hu ho hsmall
      have := hs v hv hev
      omega
    · omega

/-- Every positive even k is already present in terms n when n ≥ 3k. -/
theorem even_in_prefix_by_three_mul {k n : ℕ} (hk : 0 < k) (he : Even k) (hn : 3*k ≤ n) :
    k ∈ terms n := by
  obtain ⟨v, hv⟩ := he
  have hk2 : 2 ≤ k := by omega
  have bounded (i : ℕ) (hf : k ∉ terms i) : ∀ u ∈ terms i, u ≤ 3*k := by
    induction i with
    | zero => simp [terms]; omega
    | succ i ih =>
      have hold : k ∉ terms i := fun hm => hf (List.mem_append.mpr (.inl hm))
      intro u hu
      rcases List.mem_append.mp hu with hm | hm
      · exact ih hold u hm
      obtain rfl := List.mem_singleton.mp hm
      by_cases hs : ∀ w ∈ terms i, Even w → w < k
      · exact next_even_size hs (fun w hw => (size_before_even hk2 hs w hw).le)
      · push Not at hs
        obtain ⟨w, hw, ⟨b, hb⟩, hkw⟩ := hs
        have hne : k ≠ w := fun h => hold (h ▸ hw)
        obtain ⟨c, hc, hvc, _⟩ := even_gap_current (show 0 < v by omega)
          (show v < b by omega) (show 2*b ∈ terms i by simpa only [two_mul, ← hb] using hw)
          (show 2*v ∉ terms i by simpa only [two_mul, ← hv] using hold)
        have hg : 2 ≤ k.gcd ((terms i).getLastD 0) := Nat.le_of_dvd
          (Nat.gcd_pos_of_pos_left _ hk) (Nat.dvd_gcd ⟨v, by omega⟩ ⟨c, by omega⟩)
        have hm : k ∈ below (terms i) := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hk, hold, hg⟩
        rw [next, if_pos ⟨k, hm⟩]
        apply Finset.sup_le
        intro z hz
        exact (Finset.mem_range.mp (Finset.mem_filter.mp hz).1).le.trans
          (ih hold _ (last_mem_history i))
  by_contra hf
  have hc := history_card_bound (B := 3*k+1) (fun u hu => Nat.lt_succ_of_le (bounded n hf u hu))
  omega

/-- At an odd term, the history already contains every positive even k up to 2(n+1)/3. -/
theorem even_in_odd_prefix {n k : ℕ} (ho : Odd ((terms n).getLastD 0))
    (hk : 0 < k) (he : Even k) (hn : 3*k ≤ 2*(n+1)) : k ∈ terms n := by
  by_contra hf
  have hs : ∀ v ∈ terms n, Even v → v < k := by
    intro v hv hev
    exact lt_of_not_ge (fun h => hf (even_prefix_at_odd ho hv hev he hk h))
  have hk2 : 2 ≤ k := by obtain ⟨t, ht⟩ := he; omega
  have hc := history_card_bound (n := n) (B := n+1) (fun u hu => by
    have := size_before_even hk2 hs u hu
    omega)
  omega

private theorem after_even_record {n E : ℕ} (hE : 0 < E) (hEven : Even E)
    (hmem : E ∈ terms n) (hmax : ∀ u ∈ terms n, Even u → u ≤ E) :
    ∃ m, n ≤ m ∧ (terms m).getLastD 0 = E+2 ∧
      ∀ u, 0 < u → u < E+2 → Even u → u ∈ terms m := by
  have he2 : Even (E+2) := hEven.add (show Even 2 from ⟨1, rfl⟩)
  have htarget := even_in_prefix_by_three_mul (k := E+2) (by omega) he2 le_rfl
  rcases mem_history_index htarget with h | ⟨m, _, hm⟩
  · omega
  have hmn : n ≤ m := by
    by_contra! hlt
    have hbad := hmax (E+2) (mem_history_mono hlt.le (hm ▸ last_mem_history m)) he2
    omega
  refine ⟨m, hmn, hm, ?_⟩
  intro u hu hlt heu
  have he_old := mem_history_mono hmn hmem
  obtain ⟨a, ha⟩ := hEven
  obtain ⟨b, hb⟩ := heu
  by_contra hmissing
  have hne : u ≠ E := fun h => hmissing (h ▸ he_old)
  obtain ⟨c, hc, _, hca⟩ := even_gap_current (show 0 < b by omega) (show b < a by omega)
    (show 2*a ∈ terms m by simpa only [two_mul, ← ha] using he_old)
    (show 2*b ∉ terms m by simpa only [two_mul, ← hb] using hmissing)
  omega

/-- At the even term five above an odd multiple of fifteen, once the smaller
    evens are used, that multiple is the closest available candidate if missing. -/
private theorem next_five_below {m t : ℕ} (hx : (terms m).getLastD 0 = 6*t+8)
    (hfive : 5 ∣ 6*t+3) (hf : 6*t+3 ∉ terms m)
    (hev : ∀ u, 0 < u → u < 6*t+8 → Even u → u ∈ terms m) :
    next (terms m) = 6*t+3 := by
  have hdiv : 5 ∣ 6*t+8 := by omega
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (6*t+8) (by omega : 0 < 6*t+3))
    (Nat.dvd_gcd hfive hdiv)
  have hm : 6*t+3 ∈ below (terms m) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨by omega, by omega, hf, by omega⟩
  rw [next, if_pos ⟨_, hm⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hm)
  apply Finset.sup_le
  intro u hu
  change u ≤ 6*t+3
  simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hu
  obtain ⟨hlt, hpos, hfresh, hgc⟩ := hu
  by_contra! hgt
  have ho := Nat.not_even_iff_odd.mp (fun he => hfresh (hev u hpos hlt he))
  obtain ⟨s, hs⟩ := ho
  have hdiff := Nat.dvd_sub (Nat.gcd_dvd_right u (6*t+8)) (Nat.gcd_dvd_left u (6*t+8))
  rcases (show 6*t+8-u = 1 ∨ 6*t+8-u = 3 by omega) with h | h
  · rw [h] at hdiff
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiff
    omega
  · rw [h] at hdiff
    have heq := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiff).resolve_left (by omega)
    have hd3 := Nat.gcd_dvd_right u (6*t+8)
    rw [heq] at hd3
    omega

/-- An odd multiple of fifteen is covered as soon as its successor among
    the odd multiples of three is known to occur, even if the first descent skips it. -/
theorem five_dvd_triple_pred_occurs {n t : ℕ} (hx : (terms n).getLastD 0 = 6*t+9)
    (hfive : 5 ∣ 6*t+3) : ∃ j, 1 ≤ j ∧ a j = 6*t+3 := by
  by_cases hseen : 6*t+3 ∈ terms n
  · exact occurs_of_mem hseen
  rcases three_next_cases n t hx hseen with hhit | ⟨hskip, hnew⟩
  · exact occurs_of_mem (n := n+1) (List.mem_append.mpr (.inr (List.mem_singleton.mpr hhit.symm)))
  have he : Even (6*t+6) := ⟨3*t+3, by omega⟩
  have hrecord : ∀ u ∈ terms (n+1), Even u → u ≤ 6*t+6 := by
    intro u hu hev
    rcases List.mem_append.mp hu with hold | hlast
    · by_contra! hgt
      have ho : Odd ((terms n).getLastD 0) := ⟨3*t+4, by omega⟩
      exact hnew (even_prefix_at_odd ho hold hev he (by omega) hgt.le)
    · exact ((List.mem_singleton.mp hlast).trans hskip).le
  have hmem : 6*t+6 ∈ terms (n+1) :=
    List.mem_append.mpr (.inr (List.mem_singleton.mpr hskip.symm))
  obtain ⟨m, _, hlast, hev⟩ := after_even_record (by omega : 0 < 6*t+6) he hmem hrecord
  by_cases hm : 6*t+3 ∈ terms m
  · exact occurs_of_mem hm
  have hnext := next_five_below (t := t) hlast hfive hm hev
  exact occurs_of_mem (n := m+1) (List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm)))

private theorem next_odd_minFac_pred {L : List ℕ} {x : ℕ}
    (hx : L.getLastD 0 = x) (ho : Odd x) (hsize : 2 * x.minFac < x)
    (hevens : ∀ k : ℕ, 0 < k → k < x → 1 < k.gcd x → Even k → k ∈ L)
    (hmiss : x - 2 * x.minFac ∉ L) :
    next L = x - 2 * x.minFac := by
  let d := x.minFac
  change 2 * d < x at hsize
  have hdx : d ∣ x := Nat.minFac_dvd x
  have hdpos : 0 < d := Nat.minFac_pos x
  have hdprime : d.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hdg : d ∣ Nat.gcd (x - 2*d) x :=
    Nat.dvd_gcd (Nat.dvd_sub hdx (dvd_mul_left d 2)) hdx
  have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (x-2*d) (by omega)) hdg
  have hc : x - 2*d ∈ below L := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨by omega, by omega, hmiss, lt_of_lt_of_le hdprime.one_lt hgc⟩
  rw [next, if_pos ⟨_, hc⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hc)
  apply Finset.sup_le
  intro k hk
  simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hk
  obtain ⟨hkx, hkpos, hkfresh, hg⟩ := hk
  have hkodd := Nat.not_even_iff_odd.mp (fun he => hkfresh (hevens k hkpos hkx hg he))
  have hdiff_even : Even (x-k) := by
    obtain ⟨u, hu⟩ := ho
    obtain ⟨v, hv⟩ := hkodd
    exact ⟨u-v, by omega⟩
  let g := k.gcd x
  have hgx : g ∣ x := Nat.gcd_dvd_right k x
  have hgd : g ∣ x-k := Nat.dvd_sub hgx (Nat.gcd_dvd_left k x)
  have hmin : d ≤ g := Nat.minFac_le_of_dvd hg hgx
  have hnot_even : ¬ Even g := fun he => (Nat.not_even_iff_odd.mpr ho)
    (even_iff_two_dvd.mpr (he.two_dvd.trans hgx))
  have hne : x-k ≠ g := fun he => hnot_even (he ▸ hdiff_even)
  have hle := Nat.le_of_dvd (by omega : 0 < x-k) hgd
  have hle' := Nat.le_of_dvd (by omega : 0 < x-k-g) (Nat.dvd_sub hgd (dvd_refl g))
  change k ≤ x - 2*d
  omega

/-- An occurring odd composite x forces x - 2 minFac(x) if x is entered on a
    descent, is reached late, or shares its smallest prime factor with the preceding term. -/
theorem odd_minFac_pred_occurs {n x : ℕ} (hn : next (terms n) = x)
    (ho : Odd x) (hsize : 2*x.minFac < x)
    (hentry : x < (terms n).getLastD 0 ∨ 3*x ≤ 2*(n+2) ∨ x.minFac ∣ (terms n).getLastD 0) :
    ∃ j, 1 ≤ j ∧ a j = x - 2*x.minFac := by
  have hlast : (terms (n+1)).getLastD 0 = x := by simpa only [terms, List.getLastD_concat] using hn
  have handle (hev : ∀ k, 0 < k → k < x → Even k → k ∈ terms (n+1)) :
      ∃ j, 1 ≤ j ∧ a j = x - 2*x.minFac := by
    by_cases hseen : x - 2*x.minFac ∈ terms (n+1)
    · exact occurs_of_mem hseen
    · have hnext := next_odd_minFac_pred hlast ho hsize (fun k hk hlt _ he => hev k hk hlt he) hseen
      exact occurs_of_mem (n := n+2) (List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm)))
  have hdesc (hd : x < (terms n).getLastD 0) : ∃ j, 1 ≤ j ∧ a j = x - 2*x.minFac := by
    have hpos := Nat.minFac_pos x
    obtain ⟨v, hv, he, _, hb⟩ := even_witness_before_odd hn ho (by omega)
    exact handle (fun k hk hlt hev => even_prefix_at_odd (hlast ▸ ho)
      (mem_history_mono (Nat.le_succ n) hv) he hev hk (hlt.trans (hb hd)).le)
  rcases hentry with hd | ht | hfac
  · exact hdesc hd
  · exact handle (fun k hk hlt hev => even_in_odd_prefix (hlast ▸ ho) hk hev (by omega))
  · rcases powpred_direction hn (by omega) with hd | ⟨hup, _⟩
    · exact hdesc (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
    · have hdx := Nat.minFac_dvd x
      have hdy := Nat.dvd_sub hdx (dvd_mul_left x.minFac 2)
      have hp := (Nat.minFac_prime (show x ≠ 1 by have := Nat.minFac_pos x; omega)).one_lt
      have hg := Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left ((terms n).getLastD 0) (show 0 < x-2*x.minFac by omega))
        (Nat.dvd_gcd hdy hfac)
      apply occurs_of_upward_step n _ (by omega) (hp.trans_le hg)
      · rwa [hn]
      · rw [hn]; omega

/-- An occurring odd prime power forces the preceding odd multiple of its base to occur. -/
theorem odd_prime_power_pred_occurs
    {q e : ℕ} (hp : q.Prime) (ho : Odd q) (he : 2 ≤ e)
    (hocc : ∃ n, 1 ≤ n ∧ a n = q^e) : ∃ n, 1 ≤ n ∧ a n = q^e - 2*q := by
  let x := q^e
  have hq : 3 ≤ q := by obtain ⟨v, hv⟩ := ho; have := hp.two_le; omega
  have hx : 3*q ≤ x := by
    calc 3*q ≤ q*q := Nat.mul_le_mul_right _ hq
         _ = q^2 := (pow_two q).symm
         _ ≤ x := Nat.pow_le_pow_right hp.pos he
  have div_of_gcd {k : ℕ} (hg : 1 < k.gcd x) : q ∣ k := by
    by_contra hn
    exact (Nat.ne_of_gt hg) ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e).gcd_eq_one
  obtain ⟨n, _, hn⟩ := hocc
  have hm : x ∈ terms (n-1) := by
    change q^e ∈ _
    rw [← hn]
    have hlen : n-1 < (terms (n-1)).length := by rw [history_length]; omega
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem _
  rcases mem_history_index hm with hx1 | ⟨i, _, hi⟩
  · omega
  cases i with
  | zero => change 2 = x at hi; omega
  | succ i =>
    have hn : next (terms i) = x := by simpa only [terms, List.getLastD_concat] using hi

    have hfac : x.minFac = q := hp.pow_minFac (by omega : e ≠ 0)
    have hg : 1 < x.gcd ((terms i).getLastD 0) :=
      (powpred_direction hn (by omega)).elim
        (fun hd => (Finset.mem_filter.mp hd).2.2.2) And.right
    have hd := div_of_gcd (by rwa [Nat.gcd_comm])
    have hh := odd_minFac_pred_occurs hn (show Odd x from ho.pow)
      (show 2*x.minFac < x by omega) (Or.inr (Or.inr (hfac ▸ hd)))
    simpa only [hfac] using hh

private theorem index_of_occurrence {x : ℕ} (hx : 1 < x)
    (h : ∃ t, 1 ≤ t ∧ a t = x) : ∃ n, (terms n).getLastD 0 = x := by
  obtain ⟨t, _, ht⟩ := h
  have hm : x ∈ terms (t-1) := by
    rw [← ht]
    have hlen : t-1 < (terms (t-1)).length := by rw [history_length]; omega
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem _
  rcases mem_history_index hm with h | ⟨i, _, hi⟩
  · omega
  · exact ⟨i, hi⟩

private theorem prime_power_ne_odd_prime_power_pred {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ho : Odd q) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    p^a ≠ q^b - 2*q := by
  intro he
  have hsq : q^2 ∣ q^b := pow_dvd_pow q hb
  have hdiv : q ∣ p^a := by
    rw [he]
    exact Nat.dvd_sub ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq) (dvd_mul_left q 2)
  have hqp : q = p := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hdiv)).resolve_left hq.ne_one
  subst p
  have hlo : 2*q ≤ q^b := calc
    2*q ≤ q*q := Nat.mul_le_mul_right q hq.two_le
    _ = q^2 := (sq q).symm
    _ ≤ q^b := Nat.pow_le_pow_right hq.pos hb
  have hdiff : q^b - q^a = 2*q := by omega
  have htwo : q ∣ 2 := by
    apply Nat.dvd_of_mul_dvd_mul_left hq.pos
    simpa only [← sq, Nat.mul_comm q 2, ← hdiff] using
      (Nat.dvd_sub hsq (pow_dvd_pow q ha) : q^2 ∣ q^b - q^a)
  obtain ⟨j, hj⟩ := ho
  have := Nat.le_of_dvd (by decide : 0 < 2) htwo
  have := hq.two_le
  omega

/-- Every odd prime has a multiple at which the sequence takes an upward step. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ i : ℕ, p ∣ (terms i).getLastD 0 ∧ (terms i).getLastD 0 < next (terms i)

/-- Coverage of odd composites left after the three divisibility reductions. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → Odd k → ¬ k.Prime → ¬ 15 ∣ k →
  (∀ p : ℕ, p.Prime → k ≠ 3*p) →
  (∀ q e : ℕ, q.Prime → Odd q → 2 ≤ e → k ≠ q^e - 2*q) →
  ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386482.main := by
  intro hup hrest
  have primes (p : ℕ) (hp : p.Prime) (ho : Odd p) : ∃ n, 1 ≤ n ∧ a n = p :=
    (prime_occurs_iff_upward_multiple hp).mpr (hup p hp ho)
  have basic (k : ℕ) (hk : 1 < k) (ho : Odd k) (h15 : ¬ 15 ∣ k)
      (hpow : ∀ q e : ℕ, q.Prime → Odd q → 2 ≤ e → k ≠ q^e - 2*q) :
      ∃ n, 1 ≤ n ∧ a n = k := by
    by_cases hp : k.Prime
    · exact primes k hp ho
    by_cases ht : ∃ p : ℕ, p.Prime ∧ k = 3*p
    · obtain ⟨p, hprime, heq⟩ := ht
      subst k
      have hop := ho.of_dvd_nat (dvd_mul_left p 3)
      exact triple_of_odd_prime_occurs hprime hop (primes p hprime hop)
    · exact hrest k hk ho hp h15 (fun p hp h => ht ⟨p,hp,h⟩) hpow
  have powers (q e : ℕ) (hq : q.Prime) (ho : Odd q) (he : 2 ≤ e) :
      ∃ n, 1 ≤ n ∧ a n = q^e := by
    apply basic (q^e) (one_lt_pow₀ hq.one_lt (by omega)) ho.pow
    · intro h
      have h3 := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 15).trans h)
      have h5 := (by decide : (5 : ℕ).Prime).dvd_of_dvd_pow ((by decide : 5 ∣ 15).trans h)
      have := (Nat.dvd_prime hq).mp h3
      have := (Nat.dvd_prime hq).mp h5
      omega
    · exact fun r b hr hor hb => prime_power_ne_odd_prime_power_pred hq hr hor he hb
  have reduced (k : ℕ) (hk : 1 < k) (ho : Odd k) (h15 : ¬ 15 ∣ k) :
      ∃ n, 1 ≤ n ∧ a n = k := by
    by_cases h : ∃ q e : ℕ, q.Prime ∧ Odd q ∧ 2 ≤ e ∧ k = q^e - 2*q
    · obtain ⟨q, e, hq, hqo, he, rfl⟩ := h
      exact odd_prime_power_pred_occurs hq hqo he (powers q e hq hqo he)
    · exact basic k hk ho h15 (fun q e hq hqo he h' => h ⟨q,e,hq,hqo,he,h'⟩)
  intro k hk
  rcases Nat.even_or_odd k with he | ho
  · exact all_positive_evens_occur k hk he
  by_cases hone : k = 1
  · exact ⟨1, by decide, hone.symm⟩
  by_cases h15 : 15 ∣ k
  · have hshift := reduced (k+6) (by omega) (ho.add_even (by decide : Even 6)) (by omega)
    obtain ⟨i, hi⟩ := index_of_occurrence (by omega : 1 < k+6) hshift
    obtain ⟨v, hv⟩ := ho
    let t := (k-3)/6
    have heq : 6*t+3 = k := by dsimp [t]; omega
    exact heq ▸ five_dvd_triple_pred_occurs (hi.trans (by omega : k+6 = 6*t+9)) (by omega)
  · exact reduced k (by omega) ho h15

end OMA.R_oeis_a386482_R1
