import OMAStatements.S_oeis_a386482

/-! Coverage of the greedy sequence in OEIS A386482. -/

namespace OMA.S_oeis_a386482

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

private theorem even_crossing {L : List ℕ} {x p : ℕ}
    (hx : L.getLastD 0 = x) (hxmem : x ∈ L) (hpos : 0 < x) (heven : Even x)
    (hlt : x < 2 * p) (hfresh : 2 * p ∉ L) (hcross : 2 * p ≤ next L) :
    next L = 2 * p ∧ ∀ y : ℕ, Even y → 0 < y → y < 2 * p → y ∈ L := by
  have hnone : ¬(below L).Nonempty := by
    intro h
    have hbound : (below L).sup id ≤ x - 1 := by
      apply Finset.sup_le
      intro k hk
      simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hk
      change k ≤ x - 1
      omega
    rw [next, if_pos h] at hcross
    omega
  have hgcd (y : ℕ) (hy : Even y) : 1 < Nat.gcd y x := by
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := heven
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right y hpos)
      (Nat.dvd_gcd ⟨u, by omega⟩ ⟨v, by omega⟩)
  have hmin {y : ℕ} (hy : Even y) (hxy : x < y) (hfree : y ∉ L) : next L ≤ y := by
    rw [next, if_neg hnone]
    apply Nat.sInf_le
    exact ⟨hx ▸ hxy, hfree, hx ▸ hgcd y hy⟩
  refine ⟨le_antisymm (hmin ⟨p, by omega⟩ hlt hfresh) hcross, ?_⟩
  intro y hy hyp hylt
  by_contra hfree
  rcases lt_trichotomy y x with h | rfl | h
  · apply hnone
    refine ⟨y, ?_⟩
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨h, hyp, hfree, hgcd y hy⟩
  · exact hfree hxmem
  · have := hmin hy h hfree
    omega

private theorem next_double_prime (L : List ℕ) (p : ℕ) (hp : p.Prime)
    (hlast : L.getLastD 0 = 2 * p) (hmiss : p ∉ L)
    (hevens : ∀ k, 0 < k → k < 2 * p → Even k → k ∈ L) : next L = p := by
  have mem_below (k : ℕ) : k ∈ below L ↔
      k < 2 * p ∧ 0 < k ∧ k ∉ L ∧ 1 < k.gcd (2 * p) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hlast]
  have hd : p ∣ 2 * p := ⟨2, by omega⟩
  have hmem : p ∈ below L := (mem_below _).mpr
    ⟨by have := hp.pos; omega, hp.pos, hmiss, by simpa only [Nat.gcd_eq_left hd] using hp.one_lt⟩
  rw [next, if_pos ⟨p, hmem⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hmem)
  apply Finset.sup_le
  intro k hk
  obtain ⟨hlt, hpos, hused, hg⟩ := (mem_below k).mp hk
  have hodd := Nat.not_even_iff_odd.mp (fun h => hused (hevens k hpos hlt h))
  have hdiv : p ∣ k := by
    by_contra h
    have hcop := hodd.coprime_two_right.mul_right (hp.coprime_iff_not_dvd.mpr h).symm
    exact (Nat.ne_of_gt hg) hcop.gcd_eq_one
  change k ≤ p
  by_contra! h
  have hd' : p ∣ k - p := Nat.dvd_sub hdiv (dvd_refl p)
  have := Nat.le_of_dvd (show 0 < k-p by omega) hd'
  omega

private theorem mem_history_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) :
    x ∈ terms n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n _ ih => exact List.mem_append.mpr (.inl ih)

private theorem last_injective : Function.Injective (fun n => (terms n).getLastD 0) := by
  have diff {i j : ℕ} (hij : i < j) : (terms i).getLastD 0 ≠ (terms j).getLastD 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro he
    have hm := mem_history_mono (show i ≤ j by omega) (last_mem_history i)
    rw [he, terms, List.getLastD_concat] at hm
    exact (next_fresh (history_wellformed j).1).2 hm
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (diff h he).elim
  · exact h
  · exact (diff h he.symm).elim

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

/-- Odd values of the sequence are unbounded. -/
theorem odd_terms_unbounded (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ B < a n ∧ Odd (a n) := by
  suffices hist : ∃ t x, x ∈ terms t ∧ B < x ∧ Odd x by
    obtain ⟨t, x, hm, hx, ho⟩ := hist
    obtain ⟨n, hn, ha⟩ := occurs_of_mem hm
    exact ⟨n, hn, ha ▸ hx, ha ▸ ho⟩
  by_contra! h
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp last_injective.nat_tendsto_atTop) (B+1)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((terms N).sum + B + 3)
  have hp_absent (t : ℕ) : p ∉ terms t :=
    fun hm => h t p hm (by omega) (hprime.odd_of_ne_two (by omega))
  obtain ⟨s, hs⟩ := unbounded_last (2*p) (by omega)
  have hex : ∃ t, 2*p ≤ (terms t).getLastD 0 := ⟨s, hs.le⟩
  obtain ⟨j, hcross, hmin⟩ : ∃ j, 2*p ≤ (terms j).getLastD 0 ∧
      ∀ t < j, (terms t).getLastD 0 < 2*p :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.lt_of_not_ge (Nat.find_min hex ht)⟩
  have hNj : N < j := by
    by_contra! hle
    have := List.le_sum_of_mem (mem_history_mono hle (last_mem_history j))
    omega
  cases j with
  | zero => omega
  | succ i =>
    have heven := Nat.not_odd_iff_even.mp
      (h i _ (last_mem_history i) (by have := hN i (by omega); omega))
    have hfresh : 2*p ∉ terms i := by
      intro hm
      rcases mem_history_index hm with he | ⟨t, ht, he⟩
      · omega
      · have := hmin t (by omega)
        omega
    have hstep : 2*p ≤ next (terms i) := by
      simpa only [terms, List.getLastD_concat] using hcross
    obtain ⟨heq, hall⟩ := even_crossing rfl (last_mem_history i)
      (by have := (history_wellformed i).1; omega) heven (hmin i (by omega)) hfresh hstep
    have hlast : (terms (i+1)).getLastD 0 = 2*p := by
      simpa only [terms, List.getLastD_concat] using heq
    have hpstep := next_double_prime (terms (i+1)) p hprime hlast (hp_absent _)
      (fun k hk hlt he => mem_history_mono (Nat.le_succ i) (hall k he hk hlt))
    apply hp_absent (i+2)
    exact List.mem_append.mpr (.inr (List.mem_singleton.mpr hpstep.symm))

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

private theorem mem_of_downward_step (n k : ℕ) (hk : 0 < k)
    (hg : 1 < k.gcd ((terms n).getLastD 0))
    (hlo : next (terms n) ≤ k) (hhi : k ≤ (terms n).getLastD 0) :
    k ∈ terms (n+1) := by
  rcases hlo.lt_or_eq with hlo | he
  · rcases hhi.lt_or_eq with hhi | he
    · by_cases hseen : k ∈ terms n
      · exact mem_history_mono (Nat.le_succ n) hseen
      · have hm : k ∈ below (terms n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, hk, hseen, hg⟩
        rw [next, if_pos ⟨k, hm⟩] at hlo
        exact (hlo.not_ge (Finset.le_sup (f := id) hm)).elim
    · exact mem_history_mono (Nat.le_succ n) (he ▸ last_mem_history n)
  · exact List.mem_append.mpr (.inr (List.mem_singleton.mpr he.symm))

/-- A descent certifies each compatible positive value between its endpoints. -/
theorem occurs_of_downward_step (n k : ℕ) (hk : 0 < k)
    (hg : 1 < k.gcd ((terms n).getLastD 0))
    (hlo : next (terms n) ≤ k) (hhi : k ≤ (terms n).getLastD 0) :
    ∃ t, 1 ≤ t ∧ a t = k := occurs_of_mem (mem_of_downward_step n k hk hg hlo hhi)

/-- Leaving a prime passes its entry point and covers the next multiple beyond it. -/
theorem prime_exit_above_entry {n p : ℕ} (hp : p.Prime) (hn : next (terms n) = p) :
    (terms n).getLastD 0 < next (terms (n+1)) ∧
      ∀ j : ℕ, 0 < j → j*p ≤ (terms n).getLastD 0+p →
        ∃ t, 1 ≤ t ∧ a t = j*p := by
  let x := (terms n).getLastD 0
  let y := next (terms (n+1))
  have hm := below_of_next_prime hp (history_wellformed n).1 hn
  have hg := (Finset.mem_filter.mp hm).2.2.2
  have hpx : p ∣ x := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm] using hg)
  have hlast : (terms (n+1)).getLastD 0 = p := by
    simpa only [terms, List.getLastD_concat] using hn
  obtain ⟨hy2, hf⟩ := next_fresh (history_wellformed (n+1)).1
  change 2 ≤ y at hy2
  change y ∉ terms (n+1) at hf
  have hgout : 1 < y.gcd ((terms (n+1)).getLastD 0) :=
    (powpred_direction (L := terms (n+1)) (x := y) rfl (by omega)).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have hpy : p ∣ y := prime_divides_of_gcd hp (hlast ▸ hgout)
  have hlt : p < y := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpy)
    (fun h => hf (h ▸ hlast ▸ last_mem_history (n+1)))
  have hxy : x < y := by
    have hold : y ∉ terms n := fun h => hf (mem_history_mono (Nat.le_succ n) h)
    have hne : y ≠ x := fun h => hold (h ▸ last_mem_history n)
    by_contra! hle
    have hcan : y ∈ below (terms n) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (show y < x by omega), by omega, hold, hp.one_lt.trans_le
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega : 0 < y)) (Nat.dvd_gcd hpy hpx))⟩
    have hsup : y ≤ (below (terms n)).sup id := Finset.le_sup (f := id) hcan
    rw [next, if_pos ⟨p, hm⟩] at hn
    omega
  refine ⟨hxy, ?_⟩
  intro j hj hbound
  have hdiff := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.dvd_sub hpy hpx)
  apply occurs_of_upward_step (n+1) (j*p) (Nat.mul_pos hj hp.pos)
  · rw [hlast, Nat.gcd_eq_right (dvd_mul_left p j)]
    exact hp.one_lt
  · exact hlast ▸ hlt
  · change j*p ≤ y
    change j*p ≤ x+p at hbound
    omega

/-- Descents from d*q to q cover the full grid of d-multiples above the first q
    if their intervals keep extending across the next multiple of d. -/
theorem multiples_of_linked_descents {d q₀ : ℕ} (hd : 1 < d) (Q : Set ℕ) (hfirst : q₀ ∈ Q)
    (hedge : ∀ q ∈ Q, ∃ n, (terms n).getLastD 0 = d*q ∧ next (terms n) = q)
    (hextend : ∀ q ∈ Q, ∃ r ∈ Q, q < r ∧ r ≤ d*q+d)
    {k : ℕ} (hk : 0 < k) (hdiv : d ∣ k) (hstart : q₀ ≤ k) :
    ∃ t, 1 ≤ t ∧ a t = k := by
  classical
  let S := (Finset.range (k+1)).filter (fun q => q ∈ Q)
  have hne : S.Nonempty := ⟨q₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hfirst⟩⟩
  let q := S.max' hne
  have hq : q ∈ S := Finset.max'_mem S hne
  obtain ⟨hrange, hQ⟩ := Finset.mem_filter.mp hq
  have hlo := Finset.mem_range.mp hrange
  have hhi : k ≤ d*q := by
    by_contra! h
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hdiv (dvd_mul_right d q))
    obtain ⟨r, hr, hqr, hlim⟩ := hextend q hQ
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
    exact hqr.not_ge (Finset.le_max' S r hrS)
  obtain ⟨n, hlast, hnext⟩ := hedge q hQ
  apply occurs_of_downward_step n k hk
  · rw [hlast]
    exact hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hk)
      (Nat.dvd_gcd hdiv (dvd_mul_right d q)))
  · rw [hnext]; omega
  · rwa [hlast]

private theorem factor_of_semiprime_gcd {q p z : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hg : 1 < z.gcd (q*p)) : q ∣ z ∨ p ∣ z := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : z.gcd (q*p) ≠ 1)
  have hrz := hd.trans (Nat.gcd_dvd_left z (q*p))
  rcases hr.dvd_mul.mp (hd.trans (Nat.gcd_dvd_right z (q*p))) with h | h
  · exact .inl (((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one ▸ hrz)
  · exact .inr (((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one ▸ hrz)

/-- An ascent to the product of two odd primes, with the larger prime still missing,
    forces a descent along an odd multiple of that prime. -/
theorem odd_factor_after_semiprime_ascent {n q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hoq : Odd q) (hop : Odd p) (hqp : q ≤ p) (ht : next (terms n) = q*p)
    (hu : (terms n).getLastD 0 < q*p) (hmiss : p ∉ terms n) :
    ∃ j : ℕ, Odd j ∧ j < q ∧ next (terms (n+1)) = j*p := by
  have hplt : p < q*p := by
    simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos
  have hprod : 0 < q*p := Nat.mul_pos hq.pos hp.pos
  have hgsource : 1 < ((terms n).getLastD 0).gcd (q*p) := by
    rcases powpred_direction ht hprod with hdown | ⟨_, hg⟩
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
      omega
    · simpa only [Nat.gcd_comm] using hg
  have hup : (terms n).getLastD 0 < next (terms n) := ht ▸ hu
  have qsource : q ∣ (terms n).getLastD 0 := by
    rcases factor_of_semiprime_gcd hq hp hgsource with h | h
    · exact h
    · exact (hmiss (mem_before_upward_step n p hp.pos
        (by simpa only [Nat.gcd_eq_left h] using hp.one_lt) hup (ht ▸ hplt))).elim
  have allq {z : ℕ} (hz : 0 < z) (hlt : z < q*p) (hd : q ∣ z) : z ∈ terms n := by
    apply mem_before_upward_step n z hz _ hup (ht ▸ hlt)
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz)
      (Nat.dvd_gcd hd qsource))
  have hx : (terms (n+1)).getLastD 0 = q*p := by
    simpa only [terms, List.getLastD_concat] using ht
  have hpbelow : p ∈ below (terms (n+1)) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    refine ⟨hplt, hp.pos, ?_, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact hmiss h
      · exact hplt.ne ((List.mem_singleton.mp h).trans ht)
    · simpa only [Nat.gcd_eq_left (dvd_mul_left p q)] using hp.one_lt
  let k := next (terms (n+1))
  have hk : k ∈ below (terms (n+1)) := by
    dsimp [k]
    rw [next, if_pos ⟨p, hpbelow⟩]
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨p, hpbelow⟩
  obtain ⟨hrange, hkpos, hkfresh, hkgcd⟩ := Finset.mem_filter.mp hk
  have hkle : k < q*p := hx ▸ Finset.mem_range.mp hrange
  have hpk : p ∣ k := by
    rcases factor_of_semiprime_gcd hq hp (hx ▸ hkgcd) with h | h
    · exact (hkfresh (mem_history_mono (Nat.le_succ n) (allq hkpos hkle h))).elim
    · exact h
  obtain ⟨j, hj⟩ := hpk
  have heq : k = j*p := hj.trans (Nat.mul_comm _ _)
  have hjlt : j < q := by
    by_contra! h
    exact hkle.not_ge (heq ▸ Nat.mul_le_mul_right p h)
  refine ⟨j, ?_, hjlt, heq⟩
  by_contra hjodd
  have hkeven : Even k := heq ▸ (Nat.not_odd_iff_even.mp hjodd).mul_right p
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hguard : q*(p-1) ∈ terms n :=
    allq (Nat.mul_pos hq.pos hp1)
      (Nat.mul_lt_mul_of_pos_left (by omega) hq.pos) (dvd_mul_right _ _)
  have hodd : Odd ((terms (n+1)).getLastD 0) := hx ▸ hoq.mul hop
  have hguardEven : Even (q*(p-1)) := by
    obtain ⟨r, hr⟩ := hop
    exact (show Even (p-1) from ⟨r, by omega⟩).mul_left q
  apply hkfresh (even_prefix_at_odd hodd (mem_history_mono (Nat.le_succ n) hguard)
    hguardEven hkeven hkpos ?_)
  calc
    k = j*p := heq
    _ ≤ (q-1)*p := Nat.mul_le_mul_right _ (by omega)
    _ ≤ q*(p-1) := by simp only [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]; omega

/-- After an upward step to three times an odd prime, the prime has occurred
    already or is the very next term. -/
theorem prime_at_triple_ascent {n p : ℕ} (hp : p.Prime) (hop : Odd p)
    (ht : next (terms n) = 3*p) (hu : (terms n).getLastD 0 < 3*p) :
    p ∈ terms n ∨ next (terms (n+1)) = p := by
  by_cases hm : p ∈ terms n
  · exact .inl hm
  · have h3 : 3 ≤ p := by
      obtain ⟨r, hr⟩ := hop
      have := hp.two_le
      omega
    obtain ⟨j, hj, hlt, he⟩ := odd_factor_after_semiprime_ascent (q := 3)
      (by decide) hp (by decide) hop h3 ht hu hm
    have hj1 : j = 1 := by obtain ⟨s, hs⟩ := hj; omega
    exact .inr (by simpa only [hj1, one_mul] using he)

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

/-- A multiple of an odd prime certifies its occurrence once all closer compatible
    candidates below this multiple have been used. -/
theorem prime_occurs_iff_interval_covered {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (∃ n, 1 ≤ n ∧ a n = p) ↔
      ∃ i, let x := (terms i).getLastD 0
           p < x ∧ p ∣ x ∧ ∀ k, p < k → k < x → 1 < k.gcd x → k ∈ terms i := by
  constructor
  · rintro ⟨n, _, ha⟩
    have hm : p ∈ terms (n-1) := by
      rw [← ha]
      have hi : n-1 < (terms (n-1)).length := by rw [history_length]; omega
      simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem _
    rcases mem_history_index hm with h | ⟨i, _, hi⟩
    · exact (hp.ne_one h).elim
    cases i with
    | zero =>
      have h : 2 = p := hi
      exact (by decide : ¬ Odd (2 : ℕ)) (h ▸ hodd) |>.elim
    | succ i =>
      have hh : next (terms i) = p := by simpa only [terms, List.getLastD_concat] using hi
      have hm := below_of_next_prime hp (history_wellformed i).1 hh
      obtain ⟨hr, _, _, hg⟩ := Finset.mem_filter.mp hm
      refine ⟨i, Finset.mem_range.mp hr, prime_divides_of_gcd hp (by rwa [Nat.gcd_comm]), ?_⟩
      intro k hpk hk hgk
      by_contra hfree
      have hm' : k ∈ below (terms i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by omega, hfree, hgk⟩
      have hs : k ≤ (below (terms i)).sup id := Finset.le_sup (f := id) hm'
      rw [next, if_pos ⟨p, hm⟩] at hh
      omega
  · rintro ⟨i, hpx, hd, hused⟩
    by_cases h : p ∈ terms i
    · exact occurs_of_mem h
    · have hm : p ∈ below (terms i) := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpx, hp.pos, h, by simpa only [Nat.gcd_eq_left hd] using hp.one_lt⟩
      have hnext : next (terms i) = p := by
        rw [next, if_pos ⟨p, hm⟩]
        apply le_antisymm _ (Finset.le_sup (f := id) hm)
        apply Finset.sup_le
        intro k hk
        change k ≤ p
        obtain ⟨hr, _, hfree, hg⟩ := Finset.mem_filter.mp hk
        exact le_of_not_gt (fun hpk => hfree (hused k hpk (Finset.mem_range.mp hr) hg))
      apply occurs_of_mem (n := i+1)
      exact List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm))

private theorem first_crossing_minFac (T : ℕ) (hT : 2 ≤ T) :
    ∃ i, (∀ k ∈ terms i, k ≤ T) ∧ T < next (terms i) ∧
      next (terms i) ≤ T + ((terms i).getLastD 0).minFac := by
  obtain hex := unbounded_last T hT
  obtain ⟨j, hj, hmin⟩ : ∃ j, T < (terms j).getLastD 0 ∧
      ∀ t < j, (terms t).getLastD 0 ≤ T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.le_of_not_gt (Nat.find_min hex ht)⟩
  cases j with
  | zero => exact (by simpa [terms] using hj : T < 2).not_ge hT |>.elim
  | succ i =>
    let L := terms i
    let x := L.getLastD 0
    have hx : x ≤ T := hmin i (by omega)
    have hxpos : 2 ≤ x := (history_wellformed i).1
    have hy : T < next L := by simpa only [terms, List.getLastD_concat] using hj
    have hold : ∀ k ∈ L, k ≤ T := by
      intro k hk
      rcases mem_history_index hk with rfl | ⟨t, ht, rfl⟩
      · omega
      · exact hmin t (by omega)
    have hempty : ¬(below L).Nonempty := by
      intro hn
      have hsup : (below L).sup id ≤ x := by
        apply Finset.sup_le
        intro k hk
        exact (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le
      rw [next, if_pos hn] at hy
      omega
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpx : p ∣ x := Nat.minFac_dvd _
    let b := p * (T / p) + p
    have hm := Nat.mod_add_div T p
    have hr := Nat.mod_lt T hp.pos
    have hb : T < b := by dsimp [b]; omega
    have hbp : p ∣ b := dvd_add (dvd_mul_right _ _) (dvd_refl p)
    have hgb : p ≤ Nat.gcd b x := Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right b (by omega)) (Nat.dvd_gcd hbp hpx)
    have hnext : next L ≤ b := by
      rw [next, if_neg hempty]
      apply Nat.sInf_le
      exact ⟨show x < b by omega, fun hh => hb.not_ge (hold _ hh), hp.one_lt.trans_le hgb⟩
    exact ⟨i, hold, hy, by change next L ≤ T + p; dsimp [b] at hnext; omega⟩

private theorem record_step {P : ℕ}
    (hpr : ∀ q : ℕ, q.Prime → (∃ n, 1 ≤ n ∧ a n = q) → q ≤ P)
    (T : ℕ) (hT : 2 ≤ T) :
    ∃ i, (terms i).getLastD 0 ≤ T ∧ T < next (terms i) ∧ next (terms i) ≤ T + P ∧
      ∀ q : ℕ, q.Prime → q ∣ (terms i).getLastD 0 → q ≤ P := by
  obtain ⟨i, hold, hy, hbound⟩ := first_crossing_minFac T hT
  let x := (terms i).getLastD 0
  have hx : x ≤ T := hold _ (last_mem_history i)
  have hx2 : 2 ≤ x := (history_wellformed i).1
  have hsmooth (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : q ≤ P := by
    apply hpr q hq
    apply occurs_of_upward_step i q hq.pos _ (hx.trans_lt hy)
      ((Nat.le_of_dvd (by omega : 0 < x) hd).trans (hx.trans hy.le))
    change 1 < q.gcd x
    simpa only [Nat.gcd_eq_left hd] using hq.one_lt
  exact ⟨i, hx, hy, hbound.trans (Nat.add_le_add_left
    (hsmooth x.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd x)) T), hsmooth⟩

private theorem smooth_card_le (S : Finset ℕ) (P R : ℕ)
    (hsize : ∀ x ∈ S, 0 < x ∧ x ≤ R ^ 2)
    (hsmooth : ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ x → p ≤ P) :
    S.card ≤ P.factorial * R := by
  classical
  let pairs := Finset.Icc 1 P.factorial ×ˢ Finset.Icc 1 R
  let value (z : ℕ × ℕ) := z.2 ^ 2 * z.1
  have hsub : S ⊆ pairs.image value := by
    intro x hx
    obtain ⟨hxpos, hxle⟩ := hsize x hx
    obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree x
    have hadvd : a ∣ x := hab ▸ dvd_mul_left a (b ^ 2)
    have hapos : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
    have hbpos : 0 < b := by
      by_contra! hb
      have he : b = 0 := by omega
      rw [he] at hab
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hab
      omega
    have hafact : a ∣ P.factorial := by
      rw [← Nat.prod_primeFactors_of_squarefree ha]
      apply (Nat.prod_primeFactors_dvd_iff (Nat.factorial_pos P).ne').mpr
      intro p hp
      obtain ⟨hpp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hpp, Nat.dvd_factorial hpp.pos (hsmooth x hx p hpp (hpa.trans hadvd)),
          (Nat.factorial_pos P).ne'⟩
    have hble : b ≤ R := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        b ^ 2 ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ hapos
        _ = x := hab
        _ ≤ R ^ 2 := hxle
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd (Nat.factorial_pos P) hafact⟩,
        Finset.mem_Icc.mpr ⟨hbpos, hble⟩⟩, hab⟩
  calc
    S.card ≤ (pairs.image value).card := Finset.card_le_card hsub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]

/-- Arbitrarily large primes occur as individual terms. -/
theorem prime_terms_unbounded
    (P : ℕ) : ∃ q : ℕ, P < q ∧ q.Prime ∧ ∃ n, 1 ≤ n ∧ a n = q := by
  classical
  by_contra! h
  have hpr (q : ℕ) (hq : q.Prime) (ho : ∃ n, 1 ≤ n ∧ a n = q) : q ≤ P := by
    by_contra! hgt
    obtain ⟨n, hn, ha⟩ := ho
    exact h q hgt hq n hn ha
  let T (t : ℕ) := 2 + (P+1)*t
  have records (t : ℕ) := record_step hpr (T t) (by dsimp [T]; omega)
  choose i hsrc hjump hceil hdiv using records
  let f (t : ℕ) := (terms (i t)).getLastD 0
  have sep {s t : ℕ} (hst : s < t) : T s + P ≤ T t := by
    have hh := Nat.mul_le_mul_left (P+1) (show s+1 ≤ t by omega)
    dsimp [T]
    rw [Nat.mul_add_one] at hh
    omega
  have inj : Function.Injective f := by
    intro s t he
    have hi : i s = i t := last_injective he
    have hy := congrArg (fun j => next (terms j)) hi
    rcases lt_trichotomy s t with hlt | heq | hgt
    · have := (hceil s).trans (sep hlt)
      have := hjump t
      omega
    · exact heq
    · have := (hceil t).trans (sep hgt)
      have := hjump s
      omega
  let R := (P+1)*(P.factorial+1)+2
  let N := P.factorial*R+1
  let S := (Finset.range N).image f
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hbig : T N ≤ R^2 := calc
    T N = (P+1)*P.factorial*R + (P+3) := by dsimp [T, N]; ring
    _ ≤ (P+1)*P.factorial*R + (P+3)*R := by
      have := Nat.mul_le_mul_left (P+3) hR
      omega
    _ = R^2 := by dsimp [R]; ring
  have hsize : ∀ x ∈ S, 0 < x ∧ x ≤ R^2 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have hh := (history_wellformed (i t)).1
    have hT : T t ≤ T N := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.mem_range.mp ht).le) 2
    exact ⟨show 0 < (terms (i t)).getLastD 0 by omega, (hsrc t).trans (hT.trans hbig)⟩
  have hs : ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ x → p ≤ P := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hdiv t
  have hb := smooth_card_le S P R hsize hs
  have he : S.card = N := by simp [S, Finset.card_image_of_injective _ inj]
  omega

private theorem next_odd_triple_even {L : List ℕ} {u : ℕ} (hu : 0 < u)
    (hlast : L.getLastD 0 = 6*u+3) (hfree : 6*u ∉ L) :
    next L = 6*u := by
  have hleft : 3 ∣ 6*u := ⟨2*u, by omega⟩
  have hright : 3 ∣ 6*u+3 := ⟨2*u+1, by omega⟩
  have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (6*u) (show 0 < 6*u+3 by omega))
    (Nat.dvd_gcd hleft hright)
  have hcan : 6*u ∈ below L := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hlast]
    exact ⟨by omega, by omega, hfree, by omega⟩
  rw [next, if_pos ⟨_, hcan⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hcan)
  apply Finset.sup_le
  intro k hk
  simp only [below, Finset.mem_filter, Finset.mem_range, hlast] at hk
  change k ≤ 6*u
  by_contra! h
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right k (6*u+3)) (Nat.gcd_dvd_left k (6*u+3))
  have hs := Nat.le_of_dvd (show 0 < (6*u+3)-k by omega) hd
  have he : k.gcd (6*u+3) = 2 := by omega
  have ht := Nat.gcd_dvd_right k (6*u+3)
  rw [he] at ht
  omega

private theorem earlier_triples_lt {n t : ℕ} (hx : (terms n).getLastD 0 = 6*t+9)
    (hfree : 6*t+6 ∉ terms n) :
    ∀ u, 6*u+3 ∈ terms n → 6*u+3 ≤ 6*t+9 := by
  intro u hu
  by_contra! hgt
  rcases mem_history_index hu with he | ⟨i, hin, hi⟩
  · omega
  have hit : i < n := by
    by_contra! h
    have he : i = n := by omega
    rw [he, hx] at hi
    omega
  have hguard : 6*u ∈ terms n := by
    by_cases hused : 6*u ∈ terms i
    · exact mem_history_mono hin hused
    · have hn := next_odd_triple_even (show 0 < u by omega) hi hused
      apply mem_history_mono (m := i+1) (by omega)
      exact List.mem_append.mpr (.inr (List.mem_singleton.mpr hn.symm))
  exact hfree (even_prefix_at_odd (show Odd ((terms n).getLastD 0) from ⟨3*t+4, by omega⟩)
    hguard ⟨3*u, by omega⟩ ⟨3*t+3, by omega⟩ (by omega) (by omega))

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

/-- It suffices to fill the gap immediately below each record odd multiple of three
    that is followed by a new even record three units lower. -/
theorem odd_triples_iff_record_gaps_close :
    (∀ d : ℕ, ∃ j, 1 ≤ j ∧ a j = 6*d+3) ↔
      ∀ n t : ℕ, (terms n).getLastD 0 = 6*t+9 → 6*t+3 ∉ terms n →
        (∀ u, 6*u+3 ∈ terms n → 6*u+3 ≤ 6*t+9) →
        (∀ u ∈ terms n, Even u → u < 6*t+6) → next (terms n) = 6*t+6 →
        ∃ j, 1 ≤ j ∧ a j = 6*t+3 := by
  classical
  constructor
  · intro h _ t _ _ _ _ _
    exact h t
  · intro h d
    by_contra hmiss
    have hex : ∃ u : ℕ, d < u ∧ ∃ j, 1 ≤ j ∧ a j = 6*u+3 := by
      obtain ⟨p, hdp, hp, hocc⟩ := prime_terms_unbounded (2*d+3)
      have ho := hp.odd_of_ne_two (by omega)
      obtain ⟨j, hj, he⟩ := triple_of_odd_prime_occurs hp ho hocc
      obtain ⟨u, hu⟩ := ho
      exact ⟨u, by omega, j, hj, by omega⟩
    obtain ⟨s, hds, hs, hmin⟩ :
        ∃ s, d < s ∧ (∃ j, 1 ≤ j ∧ a j = 6*s+3) ∧
          ∀ u < s, ¬(d < u ∧ ∃ j, 1 ≤ j ∧ a j = 6*u+3) :=
      ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ => Nat.find_min hex⟩
    cases s with
    | zero => omega
    | succ t =>
      have hprev : ¬∃ j, 1 ≤ j ∧ a j = 6*t+3 := by
        intro he
        by_cases heq : t = d
        · exact hmiss (heq ▸ he)
        · exact hmin t (by omega) ⟨by omega, he⟩
      obtain ⟨j, _, hj⟩ := hs
      have hm : 6*t+9 ∈ terms (j-1) := by
        have heq : 6*t+9 = a j := by omega
        rw [heq]
        have hlen : j-1 < (terms (j-1)).length := by rw [history_length]; omega
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        exact List.getElem_mem _
      rcases mem_history_index hm with he | ⟨n, _, hx⟩
      · omega
      have hf : 6*t+3 ∉ terms n := fun hm => hprev (occurs_of_mem hm)
      rcases three_next_cases n t hx hf with hn | ⟨hn, hfree⟩
      · apply hprev (occurs_of_mem (n := n+1) ?_)
        exact List.mem_append.mpr (.inr (List.mem_singleton.mpr hn.symm))
      · apply hprev (h n t hx hf (earlier_triples_lt hx hfree) ?_ hn)
        intro u hu hev
        by_contra! hle
        have ho : Odd ((terms n).getLastD 0) := ⟨3*t+4, by omega⟩
        exact hfree (even_prefix_at_odd ho hu hev ⟨3*t+3, by omega⟩ (by omega) hle)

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

private theorem even_half_witness {n z : ℕ} (hz : next (terms n) = z) (he : Even z) :
    ∃ e ∈ terms n, Even e ∧ z ≤ 2*e := by
  let y := (terms n).getLastD 0
  have hy : 2 ≤ y := (history_wellformed n).1
  have hf := next_fresh (history_wellformed n).1
  rw [hz] at hf
  rcases powpred_direction hz (by omega) with hdown | ⟨hup, hg⟩
  · have hlt : z < y := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
    rcases Nat.even_or_odd y with hey | hoy
    · exact ⟨y, last_mem_history n, hey, by omega⟩
    · obtain ⟨e, hmem, hev, hle⟩ := odd_has_large_even (last_mem_history n) hoy hy
      change 2*y ≤ 3*e at hle
      exact ⟨e, hmem, hev, by omega⟩
  · change y < z at hup
    change 1 < z.gcd y at hg
    have via (s d : ℕ) (hd : 1 < d) (hdys : d ∣ y) (hds : d ∣ s) (hs : Even s)
        (hsz : s ∣ z) (hspos : 0 < s) (hslt : s < z) :
        ∃ e ∈ terms n, Even e ∧ z ≤ 2*e := by
      have hepos : 0 < z-s := by omega
      have hsz' := Nat.dvd_sub hsz (dvd_refl s)
      have hhalf := Nat.le_of_dvd hepos hsz'
      have hgc : 1 < (z-s).gcd y := hd.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ hepos) (Nat.dvd_gcd (hds.trans hsz') hdys))
      have hemem := mem_before_upward_step n (z-s) hepos hgc
        (show (terms n).getLastD 0 < next (terms n) from hz ▸ hup) (hz ▸ (by omega))
      exact ⟨z-s, hemem, (even_iff_two_dvd.mpr (hs.two_dvd.trans hsz')), by omega⟩
    rcases Nat.even_or_odd y with hey | hoy
    · exact via 2 2 (by decide) hey.two_dvd (dvd_refl _) (by decide) he.two_dvd
        (by decide) (by omega)
    · obtain ⟨d, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : z.gcd y ≠ 1)
      have hdy := hd.trans (Nat.gcd_dvd_right z y)
      have hdz := hd.trans (Nat.gcd_dvd_left z y)
      have hodd := hoy.of_dvd_nat hdy
      have hsz := hodd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd he.two_dvd hdz
      have hle := Nat.le_of_dvd (by omega : 0 < z) hsz
      rcases hle.lt_or_eq with hs | hs
      · exact via (2*d) d hp.one_lt hdy (dvd_mul_left d 2) ⟨d, by omega⟩ hsz
          (by have := hp.pos; omega) hs
      · have hde : (terms n).getLastD 0 = d := by
          change y = d
          have hdy' := Nat.le_of_dvd (by omega : 0 < y) hdy
          by_contra hne
          have := Nat.le_of_dvd (by omega : 0 < y-d) (Nat.dvd_sub hdy (dvd_refl d))
          omega
        exfalso
        apply hf.2
        rw [← hs]
        cases n with
        | zero =>
          change 2 = d at hde
          obtain ⟨a, ha⟩ := hodd
          omega
        | succ i =>
          have hpstep : next (terms i) = d := by
            simpa only [terms, List.getLastD_concat] using hde
          exact mem_history_mono (Nat.le_succ i) (double_used_before_prime hp
            (history_wellformed i).1 (last_mem_history i) hpstep)

private theorem even_before_odd_by_prime_cap {n x P k : ℕ} (hn : next (terms n) = x)
    (ho : Odd x) (hx : 1 < x) (hfac : ∀ d : ℕ, d.Prime → d ∣ x → d ≤ P)
    (hk : 0 < k) (he : Even k) (hle : k+P ≤ x) : k ∈ terms n := by
  have before {v : ℕ} (hv : v ∈ terms n) (hev : Even v) (hkv : k ≤ v) : k ∈ terms n := by
    have hlast : (terms (n+1)).getLastD 0 = x := by
      simpa only [terms, List.getLastD_concat] using hn
    have hm := even_prefix_at_odd (hlast ▸ ho) (mem_history_mono (Nat.le_succ n) hv) hev he hk hkv
    rcases List.mem_append.mp hm with h | h
    · exact h
    · have heq : k = x := (List.mem_singleton.mp h).trans hn
      exact ((Nat.not_even_iff_odd.mpr ho) (heq ▸ he)).elim
  rcases powpred_direction hn (by omega) with hdown | ⟨hup, hg⟩
  · obtain ⟨v, hv, hev, _, hbound⟩ := even_witness_before_odd hn ho hx
    have hvx := hbound (Finset.mem_range.mp (Finset.mem_filter.mp hdown).1)
    exact before hv hev (by omega)
  · obtain ⟨d, hd, hdg⟩ := Nat.exists_prime_and_dvd (by omega : x.gcd ((terms n).getLastD 0) ≠ 1)
    have hdx := hdg.trans (Nat.gcd_dvd_left x ((terms n).getLastD 0))
    have hds := hdg.trans (Nat.gcd_dvd_right x ((terms n).getLastD 0))
    have hdP := hfac d hd hdx
    have hdpos := hd.pos
    have hdiff : d ∣ x-d := Nat.dvd_sub hdx (dvd_refl d)
    have hgdiff := hd.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left ((terms n).getLastD 0) (by omega : 0 < x-d))
      (Nat.dvd_gcd hdiff hds))
    have hm := mem_before_upward_step n (x-d) (by omega) hgdiff (hn ▸ hup) (hn ▸ by omega)
    apply before hm _ (by omega)
    have hod := ho.of_dvd_nat hdx
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hod
    exact ⟨a-b, by omega⟩

/-- After an ascent to q*p with q ≤ p, the descent either reaches p within q/2
    steps or exits the odd multiples of p via a prime divisor of a smaller
    odd coefficient. The exit term is still strictly above p. -/
theorem prime_or_smaller_factor_exit {n q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hoq : Odd q) (hop : Odd p) (hqp : q ≤ p) (ht : next (terms n) = q*p)
    (hu : (terms n).getLastD 0 < q*p) :
    p ∈ terms (n+1+q/2) ∨
      ∃ i j r : ℕ, n+2 ≤ i ∧ i < n+1+q/2 ∧ Odd j ∧ j < q ∧
        r.Prime ∧ r ∣ j ∧ (terms i).getLastD 0 = j*p ∧
        Odd (next (terms i)) ∧ p < next (terms i) ∧ next (terms i) < j*p ∧
        ¬p ∣ next (terms i) ∧ r ∣ next (terms i) := by
  classical
  let N := n+1+q/2
  by_cases hhit : p ∈ terms N
  · exact .inl hhit
  right
  by_contra hno
  have free {i : ℕ} (hi : i ≤ N) : p ∉ terms i := fun h => hhit (mem_history_mono hi h)
  obtain ⟨b, hb, hbq, hfirst⟩ := odd_factor_after_semiprime_ascent hq hp hoq hop hqp ht hu
    (free (by dsimp [N]; omega))
  have hsrc : (terms (n+1)).getLastD 0 = q*p := by
    simpa only [terms, List.getLastD_concat] using ht
  have hd : b*p < (terms (n+1)).getLastD 0 := hsrc ▸ Nat.mul_lt_mul_of_pos_right hbq hp.pos
  have hstart : (terms (n+2)).getLastD 0 = b*p := by
    simpa only [terms, List.getLastD_concat] using hfirst
  have hbp : 1 < b*p := lt_of_lt_of_le hp.one_lt (by
    have h := Nat.mul_le_mul_right p (show 1 ≤ b by obtain ⟨u, hu⟩ := hb; omega)
    simpa using h)
  obtain ⟨e, hmem, he, _, habove⟩ := even_witness_before_odd hfirst (hb.mul hop) hbp
  have full {y : ℕ} (hy : 0 < y) (hyl : y < b*p) (hye : Even y) : y ∈ terms (n+2) :=
    even_prefix_at_odd (hstart ▸ hb.mul hop) (mem_history_mono (Nat.le_succ _) hmem)
      he hye hy (hyl.trans (habove hd)).le
  have trace (j i : ℕ) (hij : n+2 ≤ i) (htime : i+j/2 ≤ N)
      (hj : Odd j) (hjb : j ≤ b) (hx : (terms i).getLastD 0 = j*p) : False := by
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      have hj1 : 1 < j := by
        obtain ⟨v, hv⟩ := hj
        by_contra! hs
        have hone : j = 1 := by omega
        exact free (i := i) (by omega) (by simpa only [hx, hone, one_mul] using last_mem_history i)
      let y := next (terms i)
      have hcan : p ∈ below (terms i) := by
        simp only [below, Finset.mem_filter, Finset.mem_range, hx]
        refine ⟨?_, hp.pos, free (by omega), ?_⟩
        · simpa using Nat.mul_lt_mul_of_pos_right hj1 hp.pos
        · simpa only [Nat.gcd_eq_left (dvd_mul_left p j)] using hp.one_lt
      have hsup : y = (below (terms i)).sup id := by
        simp only [y, next, if_pos (show (below (terms i)).Nonempty from ⟨p, hcan⟩)]
      have hylo : p ≤ y := hsup ▸ Finset.le_sup (f := id) hcan
      have hym : y ∈ below (terms i) := by
        rw [hsup]
        simpa using Finset.sup_mem_of_nonempty (f := id) ⟨p, hcan⟩
      obtain ⟨hyr, hypos, hyfresh, hyg⟩ := Finset.mem_filter.mp hym
      have hyhi : y < j*p := hx ▸ Finset.mem_range.mp hyr
      have hyo : Odd y := Nat.not_even_iff_odd.mp fun hv =>
        hyfresh (mem_history_mono hij (full hypos (hyhi.trans_le (Nat.mul_le_mul_right p hjb)) hv))
      have hnext : (terms (i+1)).getLastD 0 = y := by simp only [terms, List.getLastD_concat, y]
      have hbudget : i+1 ≤ N := by omega
      have hp_lt : p < y := lt_of_le_of_ne hylo fun h =>
        free hbudget (h ▸ hnext ▸ last_mem_history (i+1))
      by_cases hpy : p ∣ y
      · obtain ⟨s, hs⟩ := hpy
        have hys : y = s*p := hs.trans (Nat.mul_comm _ _)
        have hsj : s < j := by
          by_contra! h
          exact hyhi.not_ge (hys ▸ Nat.mul_le_mul_right p h)
        have hso : Odd s := hyo.of_dvd_nat (hys ▸ dvd_mul_right s p)
        apply ih s hsj (i+1) (by omega) _ hso (by omega) (hnext.trans hys)
        obtain ⟨u, hu⟩ := hso
        obtain ⟨v, hv⟩ := hj
        omega
      · obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd (by omega : y.gcd ((terms i).getLastD 0) ≠ 1)
        have hry := hrdiv.trans (Nat.gcd_dvd_left y _)
        have hrprod : r ∣ j*p := hx ▸ hrdiv.trans (Nat.gcd_dvd_right y _)
        have hrj := (hr.dvd_mul.mp hrprod).resolve_right fun h =>
          hpy ((((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one) ▸ hry)
        exact hno ⟨i, j, r, hij, by change i < N; omega, hj, by omega, hr, hrj,
          hx, hyo, hp_lt, hyhi, hpy, hry⟩
  apply trace b (n+2) le_rfl _ hb le_rfl hstart
  obtain ⟨s, hs⟩ := hb
  obtain ⟨t, ht'⟩ := hoq
  dsimp [N]
  omega

/-- At q*p, the unused prime p is next exactly when the odd multiples of p
    and q strictly between p and q*p are spent. This holds for every descending
    entry, and for entries in either direction when q ≤ p. -/
theorem prime_next_at_semiprime_iff {n q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hoq : Odd q) (hop : Odd p) (ht : next (terms n) = q*p) (hf : p ∉ terms n)
    (hentry : q ≤ p ∨ q*p < (terms n).getLastD 0) :
    next (terms (n+1)) = p ↔
      ∀ z, Odd z → p < z → z < q*p → (p ∣ z ∨ q ∣ z) → z ∈ terms n := by
  have hx : (terms (n+1)).getLastD 0 = q*p := by
    simpa only [terms, List.getLastD_concat] using ht
  have hp_lt : p < q*p := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp.pos
  have old {z : ℕ} (hz : z ∈ terms (n+1)) (hlt : z < q*p) : z ∈ terms n := by
    rcases List.mem_append.mp hz with h | h
    · exact h
    · exact (hlt.ne ((List.mem_singleton.mp h).trans ht)).elim
  have hpc : p ∈ below (terms (n+1)) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨hp_lt, hp.pos, fun h => hf (old h hp_lt),
      by simpa only [Nat.gcd_eq_left (dvd_mul_left p q)] using hp.one_lt⟩
  have hsup : next (terms (n+1)) = (below (terms (n+1))).sup id := by
    rw [next, if_pos (show (below (terms (n+1))).Nonempty from ⟨p, hpc⟩)]
  have hle : p ≤ next (terms (n+1)) := hsup ▸ Finset.le_sup (f := id) hpc
  constructor
  · intro he z _ hl hu hz
    by_contra hfree
    have hg : 1 < z.gcd (q*p) := by
      rcases hz with hd | hd
      · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd hd (dvd_mul_left p q)))
      · exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd hd (dvd_mul_right q p)))
    have hzcan : z ∈ below (terms (n+1)) := by
      simp only [below, Finset.mem_filter, Finset.mem_range, hx]
      exact ⟨hu, by omega, fun h => hfree (old h hu), hg⟩
    have hzle : z ≤ (below (terms (n+1))).sup id := Finset.le_sup (f := id) hzcan
    omega
  · intro hall
    apply le_antisymm _ hle
    by_contra! hgt
    let y := next (terms (n+1))
    have hy : y ∈ below (terms (n+1)) := by
      change next (terms (n+1)) ∈ _
      rw [hsup]
      simpa using Finset.sup_mem_of_nonempty (f := id) ⟨p, hpc⟩
    obtain ⟨hr, hypos, hyfree, hyg⟩ := Finset.mem_filter.mp hy
    have hyl : y < q*p := hx ▸ Finset.mem_range.mp hr
    have hdiv := (factor_of_semiprime_gcd hq hp (hx ▸ hyg)).symm
    have hyd : Odd y := by
      by_cases hd : q*p < (terms n).getLastD 0
      · obtain ⟨e, hm, he, _, hbound⟩ := even_witness_before_odd ht (hoq.mul hop)
          (hp.one_lt.trans hp_lt)
        exact Nat.not_even_iff_odd.mp fun hev => hyfree (even_prefix_at_odd (hx ▸ hoq.mul hop)
          (mem_history_mono (Nat.le_succ n) hm) he hev hypos (hyl.trans (hbound hd)).le)
      · have hneq : (terms n).getLastD 0 ≠ q*p := fun h =>
          (next_fresh (history_wellformed n).1).2 (ht ▸ h ▸ last_mem_history n)
        obtain ⟨j, hj, _, hjy⟩ := odd_factor_after_semiprime_ascent hq hp hoq hop
          (hentry.resolve_right hd) ht (by omega) hf
        simpa only [y, hjy] using hj.mul hop
    exact hyfree (mem_history_mono (Nat.le_succ n) (hall y hyd hgt hyl hdiv))

/-- Until 2k is visited, every even value seen so far is strictly below 4k. -/
private theorem even_lt_four_mul_before_double {k n : ℕ} (hk : 0 < k)
    (hf : 2*k ∉ terms n) : ∀ x ∈ terms n, Even x → x < 4*k := by
  induction n with
  | zero =>
    intro x hx _
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | succ n ih =>
    have hf' : 2*k ∉ terms n := fun hm => hf (mem_history_mono (Nat.le_succ n) hm)
    intro x hx he
    rcases List.mem_append.mp hx with hold | hnew
    · exact ih hf' x hold he
    have hxnext : next (terms n) = x := (List.mem_singleton.mp hnew).symm
    obtain ⟨e, hem, hee, hxe⟩ := even_half_witness hxnext he
    by_cases h : 2*k ≤ e
    · obtain ⟨v, hv⟩ := hee
      have hne : e ≠ 2*k := fun heq => hf' (heq ▸ hem)
      obtain ⟨c, hc, _, hcv⟩ := even_gap_current (n := n+1) hk (show k < v by omega)
        (show 2*v ∈ terms (n+1) by
          have hval : e = 2*v := by omega
          rw [← hval]
          exact mem_history_mono (Nat.le_succ n) hem) hf
      have hcur : (terms (n+1)).getLastD 0 = x := by
        simpa only [terms, List.getLastD_concat] using hxnext
      have hsmall := ih hf' e hem ⟨v, hv⟩
      omega
    · omega

/-- At a prefix that still omits 2k, the only possible multiple of an odd k
    among the terms is k itself. -/
theorem only_multiple_before_double {k n x : ℕ} (hk : Odd k)
    (hf : 2*k ∉ terms n) (hx : x ∈ terms n) (hd : k ∣ x) : x = k := by
  have hkpos : 0 < k := by obtain ⟨s, hs⟩ := hk; omega
  obtain ⟨m, hm⟩ := hd
  by_contra hne
  rcases mem_history_index hx with h1 | ⟨i, hidx, hi⟩
  · have hk1 := Nat.le_of_dvd (by omega : 0 < x) (show k ∣ x from ⟨m, hm⟩)
    omega
  have hxpos : 2 ≤ x := hi ▸ (history_wellformed i).1
  have hm3 : 3 ≤ m := by
    by_contra! hsmall
    interval_cases m
    · simp at hm; omega
    · simp at hm; exact hne hm
    · exact hf ((hm.trans (Nat.mul_comm k 2)) ▸ hx)
  have h3 : 3*k ≤ x := by simpa only [hm, Nat.mul_comm 3 k] using Nat.mul_le_mul_left k hm3
  rcases Nat.even_or_odd x with he | ho
  · have h4 := even_lt_four_mul_before_double hkpos hf x hx he
    have hm4 : 4 ≤ m := by
      by_contra! h
      have hodd : Odd x := hm ▸ hk.mul (show Odd m by exact ⟨1, by omega⟩)
      exact (Nat.not_even_iff_odd.mpr hodd) he
    have hle := Nat.mul_le_mul_left k hm4
    rw [Nat.mul_comm k 4, ← hm] at hle
    omega
  · have hxi : x ∈ terms i := hi ▸ last_mem_history i
    obtain ⟨e, he, heven, hb⟩ := odd_has_large_even hxi ho (by omega)
    have h2k := even_prefix_at_odd (hi ▸ ho) he heven (show Even (2*k) from ⟨k, by omega⟩)
      (by omega : 0 < 2*k) (by omega : 2*k ≤ e)
    exact hf (mem_history_mono hidx h2k)

/-- The first visited multiple of an odd prime is its double. -/
theorem no_prime_multiple_before_double {p n : ℕ} (hp : p.Prime) (ho : Odd p)
    (hf : 2*p ∉ terms n) : ∀ x ∈ terms n, ¬p ∣ x := by
  intro x hx hd
  have he := only_multiple_before_double ho hf hx hd
  obtain ⟨i, hi, hh⟩ := (mem_history_index (he ▸ hx)).resolve_left hp.ne_one
  cases i with
  | zero =>
    have h : 2 = p := hh
    exact (by decide : ¬ Odd (2 : ℕ)) (h ▸ ho)
  | succ i =>
    have hn : next (terms i) = p := by simpa only [terms, List.getLastD_concat] using hh
    exact hf (mem_history_mono (by omega : i ≤ n)
      (double_used_before_prime hp (history_wellformed i).1 (last_mem_history i) hn))

private theorem even_witness_of_composite_ascent {n z : ℕ} (hn : next (terms n) = z)
    (hz : 36 ≤ z) (hu : (terms n).getLastD 0 < z) (hc : ¬ ((terms n).getLastD 0).Prime) :
    ∃ e ∈ terms n, Even e ∧ 2*z ≤ 3*e := by
  let x := (terms n).getLastD 0
  let d := x.minFac
  have hx : 2 ≤ x := (history_wellformed n).1
  have hp : d.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hpos := hp.pos
  have hd : d*d ≤ x := by
    simpa only [d, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < x) hc
  have h6 : 6*d ≤ z := by
    by_cases h : d ≤ 6
    · omega
    · exact ((Nat.mul_le_mul_right d (by omega : 6 ≤ d)).trans hd).trans hu.le
  let t := (z-1)/(2*d)
  let e := 2*d*t
  have hdiv : (z-1) % (2*d) + e = z-1 := Nat.mod_add_div _ _
  have hrem := Nat.mod_lt (z-1) (show 0 < 2*d by omega)
  have hepos : 0 < e := by omega
  have hde : d ∣ e := (dvd_mul_left d 2).trans (dvd_mul_right _ t)
  have hgc : 1 < e.gcd x := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hepos) (Nat.dvd_gcd hde (Nat.minFac_dvd x)))
  have hemem := mem_before_upward_step n e hepos hgc (hn ▸ hu) (hn ▸ (by omega))
  exact ⟨e, hemem, ⟨d*t, by dsimp [e]; ring⟩, by omega⟩

private theorem even_witness_of_prime_ascent {n z : ℕ} (hn : next (terms n) = z)
    (hz : 36 ≤ z) (he : Even z) (hu : (terms n).getLastD 0 < z)
    (hp : ((terms n).getLastD 0).Prime) :
    ∃ e ∈ terms n, Even e ∧ 2*z ≤ 3*e := by
  let p := (terms n).getLastD 0
  have hp2 : 2 ≤ p := hp.two_le
  have hup : (terms n).getLastD 0 < next (terms n) := hn ▸ hu
  have hg : 1 < z.gcd p :=
    (powpred_direction hn (by omega)).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have hpz : p ∣ z := prime_divides_of_gcd hp hg
  have used {v : ℕ} (hpos : 0 < v) (hdiv : p ∣ v) (hlt : v < z) : v ∈ terms n :=
    mem_before_upward_step n v hpos (by change 1 < v.gcd p; rwa [Nat.gcd_eq_right hdiv])
      hup (hn ▸ hlt)
  by_cases hbig : 6*p ≤ z
  · refine ⟨z-2*p, used (by omega) (Nat.dvd_sub hpz (dvd_mul_left p 2)) (by omega), ?_, by omega⟩
    obtain ⟨u, hu⟩ := he
    exact ⟨u-p, by omega⟩
  have hop : Odd p := hp.odd_of_ne_two (by change p ≠ 2; omega)
  have hdz : 2*p ∣ z := hop.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd he.two_dvd hpz
  have h2le := Nat.le_of_dvd (show 0 < z by omega) hdz
  have hne : z ≠ 2*p := by
    intro h
    have hf : 2*p ∉ terms n := h ▸ hn ▸ (next_fresh (history_wellformed n).1).2
    exact no_prime_multiple_before_double hp hop hf p (last_mem_history n) (dvd_refl p)
  have h4 : z = 4*p := by
    have h := Nat.le_of_dvd (show 0 < z-2*p by omega) (Nat.dvd_sub hdz (dvd_refl _))
    by_contra! hne4
    have hd4 : 2*p ∣ 4*p := ⟨2, by ring⟩
    have := Nat.le_of_dvd (show 0 < z-4*p by omega) (Nat.dvd_sub hdz hd4)
    omega
  have hthree := used (v := 3*p) (by omega) (dvd_mul_left p 3) (by omega)
  obtain ⟨i, hin, hi⟩ := (mem_history_index hthree).resolve_left (by omega)
  cases i with
  | zero =>
    have h : 2 = 3*p := hi
    omega
  | succ i =>
    have hentry : next (terms i) = 3*p := by
      simpa only [terms, List.getLastD_concat] using hi
    have hodd : Odd (3*p) := (by decide : Odd (3 : ℕ)).mul hop
    rcases powpred_direction hentry (by omega) with hd | ⟨hasc, hgc⟩
    · have hdown := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      obtain ⟨e, hem, hev, _, hsize⟩ := even_witness_before_odd hentry hodd (by omega)
      exact ⟨e, mem_history_mono (by omega : i ≤ n) hem, hev, by have := hsize hdown; omega⟩
    · have hprev : p ∉ terms i := by
        intro hm
        obtain ⟨j, hji, hj⟩ := (mem_history_index hm).resolve_left (by omega)
        have hsame : j = n := last_injective hj
        omega
      have hui : (terms i).getLastD 0 < next (terms i) := hentry ▸ hasc
      obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd
        (show (3*p).gcd ((terms i).getLastD 0) ≠ 1 by omega)
      have hrsource := hrg.trans (Nat.gcd_dvd_right (3*p) ((terms i).getLastD 0))
      have h3source : 3 ∣ (terms i).getLastD 0 := by
        rcases hr.dvd_mul.mp (hrg.trans (Nat.gcd_dvd_left (3*p) ((terms i).getLastD 0))) with h | h
        · exact (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hr.ne_one) ▸ hrsource
        · have heq : r = p := ((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one
          have hpd : p ∣ (terms i).getLastD 0 := heq ▸ hrsource
          exact (hprev (mem_before_upward_step i p (by omega)
            (by simpa only [Nat.gcd_eq_left hpd] using hp.one_lt) hui (hentry ▸ by omega))).elim
      have hd3 : 3 ∣ 3*p-3 := Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl _)
      have hgood : 1 < (3*p-3).gcd ((terms i).getLastD 0) :=
        (by decide : 1 < 3).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.dvd_gcd hd3 h3source))
      refine ⟨3*p-3, mem_history_mono (by omega : i ≤ n)
        (mem_before_upward_step i _ (by omega) hgood hui (hentry ▸ by omega)), ?_, by omega⟩
      obtain ⟨v, hv⟩ := hop
      exact ⟨3*v, by omega⟩

private theorem earlier_even_for_large_term {n z : ℕ} (hn : next (terms n) = z)
    (hz : 36 ≤ z) : ∃ e ∈ terms n, Even e ∧ 2*z ≤ 3*e := by
  rcases Nat.even_or_odd z with he | ho
  · by_cases hu : (terms n).getLastD 0 < z
    · by_cases hp : ((terms n).getLastD 0).Prime
      · exact even_witness_of_prime_ascent hn hz he hu hp
      · exact even_witness_of_composite_ascent hn hz hu hp
    · rcases Nat.even_or_odd ((terms n).getLastD 0) with hse | hso
      · exact ⟨_, last_mem_history n, hse, by omega⟩
      · obtain ⟨e, hm, hev, hsize⟩ := odd_has_large_even (last_mem_history n) hso (by omega)
        exact ⟨e, hm, hev, by omega⟩
  · obtain ⟨e, hm, hev, hsize, _⟩ := even_witness_before_odd hn ho (by omega)
    exact ⟨e, hm, hev, hsize⟩

/-- On visiting z ≥ 36 the sequence has already accounted for every positive
    even value at most two thirds of z. -/
theorem even_covered_at_two_thirds {n z k : ℕ} (hz : z ∈ terms n) (hlarge : 36 ≤ z)
    (hk : 0 < k) (he : Even k) (hratio : 3*k ≤ 2*z) : k ∈ terms n := by
  induction n generalizing z with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  | succ n ih =>
    rcases List.mem_append.mp hz with hold | hnew
    · exact mem_history_mono (Nat.le_succ n) (ih hold hlarge hratio)
    have hnext := (List.mem_singleton.mp hnew).symm
    obtain ⟨e, hm, hev, hsz⟩ := earlier_even_for_large_term hnext hlarge
    by_contra hmiss
    have hne : k ≠ e := fun h => hmiss (h ▸ mem_history_mono (Nat.le_succ n) hm)
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hev
    have hm' := mem_history_mono (Nat.le_succ n) hm
    obtain ⟨c, hlast, _, hcb⟩ := even_gap_current (n := n+1) (show 0 < a by omega)
      (show a < b by omega) (show 2*b ∈ terms (n+1) by simpa only [two_mul, ← hb] using hm')
      (show 2*a ∉ terms (n+1) by simpa only [two_mul, ← ha] using hmiss)
    have hx : (terms (n+1)).getLastD 0 = z := by
      simpa only [terms, List.getLastD_concat] using hnext
    have hprior := ih hm (by omega : 36 ≤ e) (by omega : 3*k ≤ 2*e)
    exact hmiss (mem_history_mono (Nat.le_succ n) hprior)

/-- For an odd k, each even multiple s*k with 0 < s < k is visited before
    any larger odd multiple m*k. -/
theorem even_multiple_before_larger_odd_multiple {k s m n : ℕ}
    (hk : Odd k) (hs : 0 < s) (hse : Even s) (hsk : s < k)
    (hm : Odd m) (hsm : s < m) (hn : next (terms n) = m*k) : s*k ∈ terms n := by
  have hkp : 0 < k := by omega
  have hmp : 0 < m := by omega
  have hone : 1 < m*k :=
    lt_of_lt_of_le (by omega : 1 < m) (Nat.le_mul_of_pos_right m hkp)
  apply even_before_odd_by_prime_cap (P := max m k) hn (hm.mul hk) hone
  · intro d hp hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd hmp h).trans (le_max_left _ _)
    · exact (Nat.le_of_dvd hkp h).trans (le_max_right _ _)
  · exact Nat.mul_pos hs hkp
  · exact hse.mul_right k
  · by_cases h : m ≤ k
    · rw [max_eq_right h, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right k hsm
    · rw [max_eq_left (by omega : k ≤ m)]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ m by omega)
      have hle : t ≤ t*k := Nat.le_mul_of_pos_right t hkp
      simp only [ht, Nat.add_mul, one_mul]
      omega

/-- Before the fourth multiple of a prime at least seven appears, only its
first three positive multiples can have appeared. -/
theorem prime_multiples_before_quadruple {n p x : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hfree : 4*p ∉ terms n) (h : x ∈ terms n) (hd : p ∣ x) :
    x = p ∨ x = 2*p ∨ x = 3*p := by
  have he : Even (4*p) := ⟨2*p, by omega⟩
  have hlt : x < 6*p := by
    by_contra! hlarge
    exact hfree (even_covered_at_two_thirds h (by omega) (by omega) he (by omega))
  have hpos : 0 < x := by
    rcases mem_history_index h with h | ⟨i, _, hi⟩
    · omega
    · have := (history_wellformed i).1
      omega
  have hne5 : x ≠ 5*p := by
    rintro rfl
    rcases mem_history_index h with h | ⟨i, hin, hi⟩
    · omega
    cases i with
    | zero => change 2 = 5*p at hi; omega
    | succ j =>
      have hnext : next (terms j) = 5*p := by simpa only [terms, List.getLastD_concat] using hi
      have hem := even_multiple_before_larger_odd_multiple (hp.odd_of_ne_two (by omega))
        (by decide : 0 < 4) (by decide : Even 4) (by omega) (by decide : Odd 5) (by decide) hnext
      exact hfree (mem_history_mono (by omega : j ≤ n) hem)
  obtain ⟨j, hj⟩ := hd
  have heq : x = j*p := hj.trans (Nat.mul_comm _ _)
  have hjlt : j < 6 := by
    by_contra! hg
    exact hlt.not_ge (heq ▸ Nat.mul_le_mul_right p hg)
  have hj0 : j ≠ 0 := by rintro rfl; simp only [zero_mul] at heq; omega
  have hj4 : j ≠ 4 := fun eq => hfree (eq ▸ (heq ▸ h))
  have hj5 : j ≠ 5 := fun eq => hne5 (eq ▸ heq)
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · exact .inl (by simpa only [one_mul] using heq)
  · exact .inr (.inl heq)
  · exact .inr (.inr heq)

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

private theorem minFac_next_cases {n x : ℕ} (hx : (terms n).getLastD 0 = x)
    (ho : Odd x) (hsize : 2*x.minFac < x) (hmiss : x-2*x.minFac ∉ terms n) :
    next (terms n) = x-2*x.minFac ∨
      (next (terms n) = x-x.minFac ∧ ∀ u ∈ terms n, Even u → u < x-x.minFac) := by
  let d := x.minFac
  change 2*d < x at hsize
  have hpos : 0 < d := Nat.minFac_pos x
  have hprime : d.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hd : d ∣ x := Nat.minFac_dvd x
  have he : Even (x-d) := by
    obtain ⟨b, hb⟩ := ho.of_dvd_nat hd
    obtain ⟨a, ha⟩ := ho
    exact ⟨a-b, by omega⟩
  have hbound {k : ℕ} (hk : k < x) (hg : 1 < k.gcd x) : k ≤ x-d := by
    have hr := Nat.gcd_dvd_right k x
    have hmin : d ≤ k.gcd x := Nat.minFac_le_of_dvd hg hr
    have := Nat.le_of_dvd (by omega : 0 < x-k) (Nat.dvd_sub hr (Nat.gcd_dvd_left k x))
    omega
  by_cases hguard : x-d ∈ terms n
  · exact .inl (next_odd_minFac_pred hx ho hsize (fun k hk hlt hg hev =>
      even_prefix_at_odd (hx ▸ ho) hguard he hev hk (hbound hlt hg)) hmiss)
  · right
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (x-d) (by omega : 0 < x))
      (Nat.dvd_gcd (Nat.dvd_sub hd (dvd_refl d)) hd)
    have hm : x-d ∈ below (terms n) := by
      simp only [below, Finset.mem_filter, Finset.mem_range, hx]
      exact ⟨by omega, by omega, hguard, hprime.one_lt.trans_le hg⟩
    constructor
    · rw [next, if_pos ⟨_, hm⟩]
      apply le_antisymm _ (Finset.le_sup (f := id) hm)
      apply Finset.sup_le
      intro k hk
      simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hk
      exact hbound hk.1 hk.2.2.2
    · intro u hu heu
      by_contra! hle
      exact hguard (even_prefix_at_odd (hx ▸ ho) hu heu he (by omega) hle)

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

/-- For an occurring odd prime congruent to two modulo five, the predecessor
    of its triple among the odd multiples of three occurs as well. -/
theorem triple_sub_six_of_prime_occurs {p : ℕ} (hp : p.Prime) (hop : Odd p)
    (h5 : 5 ∣ p-2) (hocc : ∃ n, 1 ≤ n ∧ a n = p) :
    ∃ n, 1 ≤ n ∧ a n = 3*(p-2) := by
  have hpmin := hp.two_le
  obtain ⟨i, _, hi⟩ := triple_of_odd_prime_occurs hp hop hocc
  have hm : 3*p ∈ terms (i-1) := by
    rw [← hi]
    have hlen : i-1 < (terms (i-1)).length := by rw [history_length]; omega
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem _
  rcases mem_history_index hm with h | ⟨j, _, hj⟩
  · omega
  obtain ⟨s, hs⟩ := hop
  let t := s-1
  have htop : 3*p = 6*t+9 := by dsimp [t]; omega
  have hpred : 6*t+3 = 3*(p-2) := by dsimp [t]; omega
  rw [← hpred]
  exact five_dvd_triple_pred_occurs (hj.trans htop)
    (hpred ▸ h5.trans (dvd_mul_left (p-2) 3))

/-- If every sufficiently large prime occurs, then each positive odd integer
    divides arbitrarily large odd terms of the sequence. -/
theorem unbounded_odd_multiples_of_prime_coverage {P : ℕ}
    (hpr : ∀ p > P, p.Prime → ∃ n, 1 ≤ n ∧ a n = p)
    (k B : ℕ) (hk : Odd k) : ∃ n, 1 ≤ n ∧ B < a n ∧ Odd (a n) ∧ k ∣ a n := by
  have hodd : Odd (5*k) := (by decide : Odd (5 : ℕ)).mul hk
  have hkpos : 0 < k := by obtain ⟨s, hs⟩ := hk; omega
  obtain ⟨p, hlarge, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max P B + 2)
    (q := 5*k) (a := 2) (by omega) hodd.coprime_two_right.symm
  have hP : P < p := by omega
  have hB : B+2 < p := by omega
  have hdiv : 5*k ∣ p-2 := (Nat.modEq_iff_dvd' (by omega : 2 ≤ p)).mp hmod.symm
  have hop := hp.odd_of_ne_two (by omega)
  obtain ⟨n, hn, he⟩ := triple_sub_six_of_prime_occurs hp hop
    ((dvd_mul_right 5 k).trans hdiv) (hpr p hP hp)
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · omega
  · obtain ⟨s, hs⟩ := hop
    exact ⟨3*(s-1)+1, by omega⟩
  · rw [he]
    exact (dvd_mul_left k 5).trans (hdiv.trans (dvd_mul_left (p-2) 3))

private theorem last_eventually_gt (C : ℕ) :
    ∃ N, ∀ n ≥ N, C < (terms n).getLastD 0 := by
  have h := last_injective.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact Filter.eventually_atTop.mp (h.eventually (Filter.eventually_gt_atTop C))

private theorem record_after_late_triple {N n p : ℕ} (hn : N ≤ n)
    (hp : p.Prime) (ho : Odd p) (hx : (terms n).getLastD 0 = 3*p)
    (hdown : ∀ i ≥ N, Odd ((terms i).getLastD 0) → ¬ ((terms i).getLastD 0).Prime →
      next (terms i) < (terms i).getLastD 0)
    (hno : ∀ i ≥ N, Odd ((terms i).getLastD 0) → ¬ (next (terms i)).Prime)
    (hentry : ∀ i ≥ N, Odd (next (terms i)) → ¬ (next (terms i)).Prime →
      ((terms i).getLastD 0).Prime) :
    next (terms n) = 3*p-3 ∧ ∀ v ∈ terms n, Even v → v < 3*p-3 := by
  let y := next (terms n)
  have hp2 := hp.two_le
  have hcomp : ¬ ((terms n).getLastD 0).Prime := by
    rw [hx]; exact Nat.not_prime_mul (by decide) hp.ne_one
  have hxodd : Odd ((terms n).getLastD 0) := hx ▸ (by decide : Odd (3:ℕ)).mul ho
  have heven : Even y := Nat.not_odd_iff_even.mp
    (fun h => hcomp (hentry n hn h (hno n hn hxodd)))
  have hlt : y < 3*p := hx ▸ hdown n hn hxodd hcomp
  have hfresh := next_fresh (history_wellformed n).1
  have hypos : 0 < y := lt_of_lt_of_le (by decide) hfresh.1
  have hbelow : y ∈ below (terms n) := (powpred_direction rfl hypos).resolve_right
    (fun h => hlt.not_gt (hx ▸ h.1))
  have hg : 1 < y.gcd (3*p) := hx ▸ (Finset.mem_filter.mp hbelow).2.2.2
  have hgap : y+1 ≠ 3*p := by
    intro he
    rw [← he, Nat.gcd_self_add_right, Nat.gcd_one_right] at hg
    omega
  have hy : y ≤ 3*p-3 := by
    obtain ⟨u, hu⟩ := heven
    obtain ⟨v, hv⟩ := ho
    omega
  have hmax (v : ℕ) (hv : v ∈ terms n) (hev : Even v) : v < y := by
    by_contra! h
    exact hfresh.2 (even_prefix_at_odd hxodd hv hev heven hypos h)
  obtain ⟨s, hs⟩ := ho
  have he : Even (3*p-3) := ⟨3*s, by omega⟩
  have hf : 3*p-3 ∉ terms n := fun hm => hy.not_gt (hmax _ hm he)
  have hnxt := next_odd_triple_even (by omega : 0 < s)
    (show (terms n).getLastD 0 = 6*s+3 by omega) (by simpa [show 6*s = 3*p-3 by omega] using hf)
  have hyeq : y = 3*p-3 := by change next (terms n) = _; omega
  exact ⟨hyeq, fun v hv he => hyeq ▸ hmax v hv he⟩

private def occurringPrimes : Set ℕ :=
  {p | p.Prime ∧ ∃ t, 1 ≤ t ∧ a t = p}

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

private theorem occurs_from_even_base_with_small_factors {n b z : ℕ}
    (hx : (terms n).getLastD 0 = b) (hz : 0 < z) (hlt : z < b)
    (hgz : 1 < z.gcd b)
    (hev : ∀ u, 0 < u → u < b → Even u → u ∈ terms n)
    (hprime : ∀ r : ℕ, r.Prime → Odd r → r ≤ b-z → r ∣ z) :
    ∃ j, 1 ≤ j ∧ a j = z := by
  by_contra hnever
  have hf (i : ℕ) : z ∉ terms i := fun hm => hnever (occurs_of_mem hm)
  have descend (t i : ℕ) (hi : n ≤ i) (hcur : (terms i).getLastD 0 = t)
      (hzt : z < t) (htb : t ≤ b) (hg : 1 < z.gcd t) : False := by
    induction t using Nat.strong_induction_on generalizing i with
    | h t ih =>
      let y := next (terms i)
      have hm : z ∈ below (terms i) := by
        simp only [below, Finset.mem_filter, Finset.mem_range, hcur]
        exact ⟨hzt, hz, hf i, hg⟩
      have hmax : y = (below (terms i)).sup id := by
        simp only [y, next, if_pos (show (below (terms i)).Nonempty from ⟨z, hm⟩)]
      have hym : y ∈ below (terms i) := by
        rw [hmax]
        simpa using Finset.sup_mem_of_nonempty (f := id) ⟨z, hm⟩
      have hzy : z ≤ y := by rw [hmax]; exact Finset.le_sup (f := id) hm
      simp only [below, Finset.mem_filter, Finset.mem_range, hcur] at hym
      obtain ⟨hyt, hypos, hyfresh, hyg⟩ := hym
      have hyo : Odd y := Nat.not_even_iff_odd.mp fun he =>
        hyfresh (mem_history_mono hi (hev y hypos (hyt.trans_le htb) he))
      obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (by omega : y.gcd t ≠ 1)
      have hry := hrg.trans (Nat.gcd_dvd_left y t)
      have hrt := hrg.trans (Nat.gcd_dvd_right y t)
      have hsize := Nat.le_of_dvd (Nat.sub_pos_of_lt hyt) (Nat.dvd_sub hrt hry)
      have hrz := hprime r hr (hyo.of_dvd_nat hry) (by omega)
      have hgy := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hz)
        (Nat.dvd_gcd hrz hry))
      have hnext : (terms (i+1)).getLastD 0 = y := by
        simp only [terms, List.getLastD_concat, y]
      have hyne : z ≠ y := fun h => hf (i+1) (h ▸ hnext ▸ last_mem_history (i+1))
      exact ih y hyt (i+1) (by omega) hnext (lt_of_le_of_ne hzy hyne)
        (hyt.le.trans htb) hgy
  exact descend b n le_rfl hx hlt le_rfl hgz

/-- An occurring odd x forces the preceding odd multiple of its least prime
    factor d whenever that predecessor contains every odd prime up to d+2. -/
theorem minFac_pred_occurs_of_small_factors {x : ℕ} (ho : Odd x)
    (hsize : 2*x.minFac < x) (hocc : ∃ t, 1 ≤ t ∧ a t = x)
    (hprime : ∀ r : ℕ, r.Prime → Odd r → r ≤ x.minFac+2 → r ∣ x-2*x.minFac) :
    ∃ t, 1 ≤ t ∧ a t = x-2*x.minFac := by
  let d := x.minFac
  change 2*d < x at hsize
  have hd : 0 < d := Nat.minFac_pos _
  have hdo : Odd d := ho.of_dvd_nat (Nat.minFac_dvd x)
  obtain ⟨n, hx⟩ := index_of_occurrence (by omega : 1 < x) hocc
  by_cases hused : x-2*d ∈ terms n
  · exact occurs_of_mem hused
  rcases minFac_next_cases hx ho hsize hused with hh | ⟨hskip, hev⟩
  · exact occurs_of_mem (n := n+1) (List.mem_append.mpr (.inr (List.mem_singleton.mpr hh.symm)))
  have hrecord : x-d ∈ terms (n+1) :=
    List.mem_append.mpr (.inr (List.mem_singleton.mpr hskip.symm))
  have hmax (v : ℕ) (hv : v ∈ terms (n+1)) (he : Even v) : v ≤ x-d := by
    rcases List.mem_append.mp hv with h | h
    · exact (hev v h he).le
    · exact ((List.mem_singleton.mp h).trans hskip).le
  have hEven : Even (x-d) := by
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hdo
    exact ⟨a-b, by omega⟩
  obtain ⟨m, _, hm, hfull⟩ := after_even_record (by omega : 0 < x-d) hEven hrecord hmax
  let q := (d+2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : d+2 ≠ 1)
  have hqd : q ∣ d+2 := Nat.minFac_dvd _
  have hqo : Odd q := (hdo.add_even (show Even 2 from ⟨1, rfl⟩)).of_dvd_nat hqd
  have hqz : q ∣ x-2*d := hprime q hq hqo (Nat.le_of_dvd (by omega) hqd)
  have heq : x-2*d+(d+2) = x-d+2 := by omega
  have hqb : q ∣ x-d+2 := heq ▸ dvd_add hqz hqd
  have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (x-d+2) (by omega : 0 < x-2*d))
    (Nat.dvd_gcd hqz hqb)
  exact occurs_from_even_base_with_small_factors hm (by omega : 0 < x-2*d) (by omega)
    (hq.one_lt.trans_le hgc) hfull (fun r hr hor hle => hprime r hr hor (by omega))

private theorem tail_odd_composite_has_gap {N : ℕ}
    (hdown : ∀ i, N ≤ i → Odd ((terms i).getLastD 0) → ¬ Nat.Prime ((terms i).getLastD 0) →
      next (terms i) < (terms i).getLastD 0)
    (hno : ∀ i, N ≤ i → Odd ((terms i).getLastD 0) → ¬ Nat.Prime (next (terms i)))
    {n : ℕ} (hn : N ≤ n) (ho : Odd ((terms n).getLastD 0))
    (hc : ¬ Nat.Prime ((terms n).getLastD 0)) :
    ¬ ∀ v, 0 < v → v < (terms n).getLastD 0 → Even v → v ∈ terms n := by
  suffices trap : ∀ x i, N ≤ i → (terms i).getLastD 0 = x → Odd x → ¬ Nat.Prime x →
      (∀ v, 0 < v → v < x → Even v → v ∈ terms i) → False from
    trap _ _ hn rfl ho hc
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro i hi hlast hodd hcomp hfull
    have hd := hdown i hi (hlast ▸ hodd) (hlast ▸ hcomp)
    rw [hlast] at hd
    obtain ⟨hpos, hfresh⟩ := next_fresh (history_wellformed i).1
    have hodd' := Nat.not_even_iff_odd.mp
      (fun he => hfresh (hfull _ (by omega) hd he))
    exact ih (next (terms i)) hd (i+1) (by omega) (by simp only [terms, List.getLastD_concat])
      hodd' (hno i hi (hlast ▸ hodd))
      (fun v hv hvlt hev => mem_history_mono (Nat.le_succ i) (hfull v hv (hvlt.trans hd) hev))

private theorem tail_odd_composite_prime_entry {N : ℕ}
    (hdown : ∀ i, N ≤ i → Odd ((terms i).getLastD 0) → ¬ Nat.Prime ((terms i).getLastD 0) →
      next (terms i) < (terms i).getLastD 0)
    (hno : ∀ i, N ≤ i → Odd ((terms i).getLastD 0) → ¬ Nat.Prime (next (terms i)))
    {n : ℕ} (hn : N ≤ n) (ho : Odd (next (terms n))) (hc : ¬ Nat.Prime (next (terms n))) :
    Nat.Prime ((terms n).getLastD 0) ∧ (terms n).getLastD 0 < next (terms n) ∧
      ∀ v ∈ terms (n+1), Even v → v < next (terms n) := by
  let x := next (terms n)
  let z := (terms n).getLastD 0
  have hx : (terms (n+1)).getLastD 0 = x := by simp only [terms, List.getLastD_concat]; rfl
  have hox : Odd ((terms (n+1)).getLastD 0) := hx ▸ ho
  have gap := tail_odd_composite_has_gap hdown hno (Nat.le_trans hn (Nat.le_succ n)) hox (hx ▸ hc)
  rw [hx] at gap
  have evens_lt (v : ℕ) (hv : v ∈ terms (n+1)) (he : Even v) : v < x := by
    by_contra! hle
    apply gap
    intro u hu hux heu
    exact even_prefix_at_odd hox hv he heu hu (hux.le.trans hle)
  have hxpos : 2 ≤ x := (next_fresh (history_wellformed n).1).1
  have hup : z < x := by
    by_contra! hz
    have hne : z ≠ x := by
      intro h
      apply (next_fresh (history_wellformed n).1).2
      change x ∈ terms n
      rw [← h]
      exact last_mem_history n
    obtain ⟨v, hv, he, _, hdownv⟩ := even_witness_before_odd (n := n) (x := x) rfl ho (by omega)
    have := evens_lt v (mem_history_mono (Nat.le_succ n) hv) he
    have := hdownv (by change x < z; omega)
    omega
  have hoz : Odd z := by
    apply Nat.not_even_iff_odd.mp
    intro hez
    apply gap
    intro v hv hvlt hev
    have dg : 2 ∣ v.gcd z := Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp hez)
    have hzp : 0 < z := lt_of_lt_of_le (by decide : 0 < 2) (history_wellformed n).1
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right v hzp) dg
    exact mem_history_mono (Nat.le_succ n) (mem_before_upward_step n v hv hg hup hvlt)
  refine ⟨?_, hup, evens_lt⟩
  by_contra hnp
  exact hup.not_gt (hdown n hn hoz hnp)

/-- An even term above a completed even prefix must rise unless it is twice a
prime, when all late even-to-odd steps enter a prime from its double. -/
private theorem even_base_up {N m z : ℕ} (hm : N ≤ m)
    (htail : ∀ i ≥ N, Even ((terms i).getLastD 0) → Odd (next (terms i)) →
      (next (terms i)).Prime ∧ (terms i).getLastD 0 = 2 * next (terms i))
    (hz : (terms m).getLastD 0 = z) (he : Even z)
    (hbelow : ∀ k, 0 < k → k < z → Even k → k ∈ terms m)
    (hnot : ∀ p, p.Prime → z ≠ 2*p) : z < next (terms m) := by
  obtain ⟨hpos, hf⟩ := next_fresh (history_wellformed m).1
  by_contra! h
  have hne : next (terms m) ≠ z := by
    intro eq
    exact hf (eq ▸ hz ▸ last_mem_history m)
  rcases Nat.even_or_odd (next (terms m)) with he' | ho
  · exact hf (hbelow _ (by omega) (by omega) he')
  · obtain ⟨hp, hh⟩ := htail m hm (hz ▸ he) ho
    exact hnot _ hp (hz.symm.trans hh)

/-- An upward departure from a large base excludes an odd prime divisor whose
fifth multiple fits below the base, when large odd multiples of five are absent. -/
private theorem no_odd_factor_at_even_base {B0 m z d : ℕ}
    (hmiss : ∀ v, B0 < v → Odd v → 5 ∣ v → ∀ i, v ∉ terms i)
    (hl : 20*(B0+1)^2 < z) (hz : (terms m).getLastD 0 = z)
    (hup : z < next (terms m)) (hd : 1 < d) (ho : Odd d)
    (hdz : d ∣ z) (hfit : 5*d < z) : False := by
  have bad (w : ℕ) (hb : B0 < w) (hsmall : w < z) (hod : Odd w)
      (hfive : 5 ∣ w) (hdw : d ∣ w) : False := by
    have hg : d ∣ w.gcd z := Nat.dvd_gcd hdw hdz
    have hgpos := Nat.gcd_pos_of_pos_left z (show 0 < w by omega)
    have hglt : 1 < w.gcd z := lt_of_lt_of_le hd (Nat.le_of_dvd hgpos hg)
    exact hmiss w hb hod hfive m
      (mem_before_upward_step m w (by omega) (hz ▸ hglt) (hz ▸ hup) (by omega))
  by_cases h : B0 < 5*d
  · exact bad (5*d) h hfit ((by decide : Odd (5 : ℕ)).mul ho)
      (dvd_mul_right 5 d) (dvd_mul_left d 5)
  · have hle : 5*d ≤ B0 := by omega
    have hbig : B0 < 5*d*(2*B0+1) := by nlinarith [Nat.zero_le (d*B0)]
    have hsmall : 5*d*(2*B0+1) < z := by
      have hmul := Nat.mul_le_mul_right (2*B0+1) hle
      nlinarith
    exact bad _ hbig hsmall (((by decide : Odd (5 : ℕ)).mul ho).mul ⟨B0, by omega⟩)
      ((dvd_mul_right 5 d).trans (dvd_mul_right _ _))
      ((dvd_mul_left d 5).trans (dvd_mul_right _ _))

private theorem even_record_base_constraints {B0 N n R : ℕ}
    (hmiss : ∀ v, B0 < v → Odd v → 5 ∣ v → ∀ i, v ∉ terms i)
    (htail : ∀ i ≥ N, Even ((terms i).getLastD 0) → Odd (next (terms i)) →
      (next (terms i)).Prime ∧ (terms i).getLastD 0 = 2 * next (terms i))
    (hn : N ≤ n) (hl : 20*(B0+1)^2 < R) (he : Even R)
    (hr : R ∈ terms n) (hmax : ∀ u ∈ terms n, Even u → u ≤ R) :
    (R+2) % 3 ≠ 0 ∧ (8 ∣ R+2 → ∃ j : ℕ, R+2 = 2^j) := by
  have hR : 20 ≤ R := by
    have hpos : 0 < (B0+1)^2 := pow_pos (by omega) _
    omega
  obtain ⟨m, hm, hz, hbelow⟩ := after_even_record (by omega) he hr hmax
  have hev : Even (R+2) := he.add (by decide : Even (2 : ℕ))
  have hlarge : 20*(B0+1)^2 < R+2 := by omega
  constructor
  · intro h3
    have hd : 3 ∣ R+2 := Nat.dvd_of_mod_eq_zero h3
    have hup := even_base_up (hn.trans hm) htail hz hev hbelow (by
      intro p hp heq
      have hd' : 3 ∣ p := by omega
      rcases (Nat.dvd_prime hp).mp hd' with h | h <;> omega)
    exact no_odd_factor_at_even_base hmiss hlarge hz hup (d := 3) (by decide)
      (by decide) hd (by omega)
  · intro h8
    have hup := even_base_up (hn.trans hm) htail hz hev hbelow (by
      intro p hp heq
      have hd' : 2 ∣ p := by omega
      rcases (Nat.dvd_prime hp).mp hd' with h | h <;> omega)
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro d hp hd
    by_contra hne
    have ho := hp.odd_of_ne_two hne
    have hcop : Nat.Coprime 8 d := by
      simpa using ho.coprime_two_right.symm.pow_left 3
    have hprod := hcop.mul_dvd_of_dvd_of_dvd h8 hd
    have hle := Nat.le_of_dvd (show 0 < R+2 by omega) hprod
    exact no_odd_factor_at_even_base hmiss hlarge hz hup hp.one_lt ho hd (by omega)

private def WasEvenRecord (R : ℕ) : Prop :=
  Even R ∧ ∃ n, R ∈ terms n ∧ ∀ v ∈ terms n, Even v → v ≤ R

private theorem descending_even_step {n : ℕ} (hsrc : Even ((terms n).getLastD 0))
    (hdst : Even (next (terms n))) (hdown : next (terms n) < (terms n).getLastD 0) :
    (terms n).getLastD 0 = next (terms n)+2 := by
  obtain ⟨a, ha⟩ := hsrc
  obtain ⟨b, hb⟩ := hdst
  obtain ⟨hpos, hfresh⟩ := next_fresh (history_wellformed n).1
  by_contra hgap
  have hbmiss : 2*b ∉ terms n := by simpa only [two_mul, ← hb] using hfresh
  have hpred : 2*(a-1) ∉ terms n := by
    intro h
    obtain ⟨c, hc, _, hca⟩ := even_gap_current (show 0 < b by omega)
      (show b < a-1 by omega) h hbmiss
    omega
  have hn := next_even_pred (show 0 < a-1 by omega)
    (show (terms n).getLastD 0 = 2*(a-1+1) by omega) hpred
  omega

private theorem next_at_double_prime {n p : ℕ} (hp : p.Prime)
    (hx : (terms n).getLastD 0 = 2*p) (hf : p ∉ terms n) :
    next (terms n) = if 2*p-2 ∈ terms n then p else 2*p-2 := by
  have hp2 := hp.two_le
  by_cases hm : 2*p-2 ∈ terms n
  · rw [if_pos hm]
    apply next_double_prime (terms n) p hp hx hf
    rintro y hpos hlt ⟨v, hv⟩
    by_contra hnew
    have hyne : y ≠ 2*p-2 := fun h => hnew (h ▸ hm)
    obtain ⟨c, hcur, _, hle⟩ := even_gap_current (show 0 < v by omega)
      (show v < p-1 by omega) (show 2*(p-1) ∈ terms n by
        rwa [Nat.mul_sub, Nat.mul_one]) (show 2*v ∉ terms n by simpa [two_mul, ← hv] using hnew)
    omega
  · rw [if_neg hm]
    have hpred : 2*(p-1) ∉ terms n := by rwa [Nat.mul_sub, Nat.mul_one]
    have hnext := next_even_pred (show 0 < p-1 by omega)
      (show (terms n).getLastD 0 = 2*(p-1+1) by omega) hpred
    omega

private theorem pred_double_mem_iff_record {n p : ℕ} (hp : 1 < p)
    (hx : (terms n).getLastD 0 = 2*p) :
    2*p-2 ∈ terms n ↔ WasEvenRecord (2*p-2) := by
  constructor
  · intro hprev
    rcases mem_history_index hprev with h | ⟨i, hin, hi⟩
    · omega
    have hlt : i < n := by
      by_contra! hle
      have heq : i = n := by omega
      rw [heq, hx] at hi
      omega
    have habs : 2*p ∉ terms i := by
      intro h
      rcases mem_history_index h with h | ⟨j, hj, hj'⟩
      · omega
      · have := last_injective (hj'.trans hx.symm)
        omega
    refine ⟨⟨p-1, by omega⟩, i, hi ▸ last_mem_history i, ?_⟩
    intro v hv hev
    by_contra! hgt
    obtain ⟨a, ha⟩ := hev
    have hne : v ≠ 2*p := fun he => habs (he ▸ hv)
    obtain ⟨c, hc, hpc, _⟩ := even_gap_current (show 0 < p by omega)
      (show p < a by omega) (show 2*a ∈ terms i by simpa only [two_mul, ← ha] using hv) habs
    omega
  · rintro ⟨_, i, hmem, hmax⟩
    by_cases hi : i ≤ n
    · exact mem_history_mono hi hmem
    · have hm := mem_history_mono (show n ≤ i by omega) (last_mem_history n)
      rw [hx] at hm
      have := hmax (2*p) hm ⟨p, by omega⟩
      omega

private theorem next_at_double_iff_record {n p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : (terms n).getLastD 0 = 2*p) (hf : p ∉ terms n) :
    next (terms n) = p ↔ WasEvenRecord (2*p-2) := by
  rw [next_at_double_prime hp hx hf, ← pred_double_mem_iff_record hp.one_lt hx]
  by_cases hm : 2*p-2 ∈ terms n
  · simp [hm]
  · obtain ⟨v, hv⟩ := ho
    have hp2 := hp.two_le
    simp [hm, show 2*p-2 ≠ p by omega]

private theorem a_add_two_eq_last (n : ℕ) : a (n+2) = (terms n).getLastD 0 := by
  change (terms n ++ [next (terms n)]).getD (n+1) 0 = _
  rw [List.getD_append _ _ _ _ (by rw [history_length]; omega)]
  simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    history_length]

/-- At 4p, a still unused prime p is selected exactly when both 4p-2 and 3p have already appeared. -/
theorem next_at_quadruple_prime {n p : ℕ} (hp : p.Prime)
    (hx : (terms n).getLastD 0 = 4*p) (hf : p ∉ terms n) :
    next (terms n) = if 4*p-2 ∈ terms n then
      (if 3*p ∈ terms n then p else 3*p) else 4*p-2 := by
  have hp2 := hp.two_le
  by_cases hm : 4*p-2 ∈ terms n
  · rw [if_pos hm]
    have can {v : ℕ} (hv : 0 < v) (hlt : v < 4*p) (hfree : v ∉ terms n)
        (hd : p ∣ v) : v ∈ below (terms n) := by
      simp only [below, Finset.mem_filter, Finset.mem_range, hx]
      refine ⟨hlt, hv, hfree, hp.one_lt.trans_le ?_⟩
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv)
        (Nat.dvd_gcd hd (dvd_mul_left p 4))
    have hcan := can hp.pos (by omega) hf (dvd_refl p)
    let y := next (terms n)
    have hmax : y = (below (terms n)).sup id := by
      simp only [y, next, if_pos (show (below (terms n)).Nonempty from ⟨p, hcan⟩)]
    have hy : y ∈ below (terms n) := by
      rw [hmax]
      simpa using Finset.sup_mem_of_nonempty (f := id) ⟨p, hcan⟩
    simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hy
    obtain ⟨hlt, hpos, hnew, hgc⟩ := hy
    have hodd : Odd y := Nat.not_even_iff_odd.mp fun he => by
      have hstep := descending_even_step (n := n) (hx ▸ ⟨2*p, by omega⟩) he (hx ▸ hlt)
      change (terms n).getLastD 0 = y+2 at hstep
      exact hnew ((show y = 4*p-2 by omega) ▸ hm)
    have hpy : p ∣ y := by
      by_contra h
      have hfour : y.Coprime 4 := by simpa using hodd.coprime_two_right.pow_right 2
      exact (Nat.ne_of_gt hgc) (hfour.mul_right (hp.coprime_iff_not_dvd.mpr h).symm).gcd_eq_one
    obtain ⟨j, hj⟩ := hpy
    have hjlt : j < 4 := by
      by_contra! h
      have hle := Nat.mul_le_mul_left p h
      rw [Nat.mul_comm p 4, ← hj] at hle
      omega
    have hcases : y = p ∨ y = 3*p := by
      interval_cases j
      · simp at hj; omega
      · exact .inl (by simpa using hj)
      · exact ((Nat.not_even_iff_odd.mpr hodd) ⟨p, by simpa [Nat.mul_two] using hj⟩).elim
      · exact .inr (by simpa only [Nat.mul_comm p 3] using hj)
    change y = _
    by_cases hthree : 3*p ∈ terms n
    · rw [if_pos hthree]
      exact hcases.resolve_right (fun h => hnew (h ▸ hthree))
    · rw [if_neg hthree]
      have hcan3 := can (v := 3*p) (by omega) (by omega) hthree (dvd_mul_left p 3)
      have hy3 : 3*p ≤ y := by rw [hmax]; exact Finset.le_sup (f := id) hcan3
      omega
  · rw [if_neg hm]
    have hpred : 2*(2*p-1) ∉ terms n := by simpa [show 2*(2*p-1) = 4*p-2 by omega] using hm
    have hnext := next_even_pred (show 0 < 2*p-1 by omega)
      (show (terms n).getLastD 0 = 2*(2*p-1+1) by omega) hpred
    omega

/-- The first multiple of an odd prime is reached at 2p. Its visit either gives
    2p, p, 3p or lies inside the consecutive even descent 2p+2, 2p, 2p-2.
    The first case occurs exactly when 2p-2 was an even record. -/
theorem first_prime_multiple_itinerary {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ i : ℕ, 3 ≤ i ∧ i ≤ max 36 (3*p) ∧ a i = 2*p ∧
      (∀ j, 1 ≤ j → j < i → ¬p ∣ a j) ∧
      (a (i+1) = p ↔ ∃ m, 2*p-2 ∈ terms m ∧ ∀ v ∈ terms m, Even v → v ≤ 2*p-2) ∧
      ((a (i+1) = p ∧ a (i+2) = 3*p) ∨
        (a (i-1) = 2*p+2 ∧ a (i+1) = 2*p-2)) := by
  have hp2 := hp.two_le
  have hdouble : Even (2*p) := ⟨p, by omega⟩
  let T := max 36 (3*p)
  have hT : 36 ≤ T := le_max_left _ _
  have hT' : 3*p ≤ T := le_max_right _ _
  have hex : 2*p ∈ terms (T-2) := by
    by_contra hf
    have sub : (terms (T-2)).toFinset ⊆ (Finset.range T).erase p := by
      intro x hx
      have hmem := List.mem_toFinset.mp hx
      apply Finset.mem_erase.mpr
      refine ⟨fun he => no_prime_multiple_before_double hp ho hf x hmem (he ▸ dvd_refl p), ?_⟩
      apply Finset.mem_range.mpr
      exact lt_of_not_ge (fun h => hf (even_covered_at_two_thirds hmem (by omega)
        (by omega : 0 < 2*p) hdouble (by omega)))
    have hcard := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (history_wellformed _).2, history_length,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : p < T)), Finset.card_range] at hcard
    omega
  obtain ⟨m, hm, hlast⟩ := (mem_history_index hex).resolve_left (by omega)
  cases m with
  | zero =>
    have h : 2 = 2*p := hlast
    omega
  | succ n =>
    have hn : next (terms n) = 2*p := by simpa only [terms, List.getLastD_concat] using hlast
    have hf : 2*p ∉ terms n := hn ▸ (next_fresh (history_wellformed n).1).2
    have clear := no_prime_multiple_before_double hp ho hf
    have freshAfter {x : ℕ} (hd : p ∣ x) (hneq : x ≠ 2*p) : x ∉ terms (n+1) := by
      intro hx
      rcases List.mem_append.mp hx with h | h
      · exact clear x h hd
      · exact hneq ((List.mem_singleton.mp h).trans hn)
    have hpfree := freshAfter (dvd_refl p) (by omega : p ≠ 2*p)
    have htrfree := freshAfter (dvd_mul_left p 3) (by omega : 3*p ≠ 2*p)
    have hbefore (j : ℕ) (hj : 1 ≤ j) (hlt : j < n+3) : ¬p ∣ a j := by
      by_cases h1 : j = 1
      · rw [h1, show a 1 = 1 by rfl]
        exact hp.not_dvd_one
      · have heq : j = (j-2)+2 := by omega
        have ha : a j = (terms (j-2)).getLastD 0 := by
          conv_lhs => rw [heq]
          exact a_add_two_eq_last _
        exact clear _ (ha ▸ mem_history_mono (by omega : j-2 ≤ n) (last_mem_history (j-2)))
    have hnext : a (n+3+1) = next (terms (n+1)) := by
      simpa only [terms, List.getLastD_concat] using a_add_two_eq_last (n+2)
    have heprev : Even (2*p-2) := ⟨p-1, by omega⟩
    refine ⟨n+3, by omega, by omega, (a_add_two_eq_last (n+1)).trans hlast,
      hbefore, ?_, ?_⟩
    · rw [hnext, next_at_double_iff_record hp ho hlast hpfree]
      exact ⟨And.right, fun h => ⟨heprev, h⟩⟩
    · have hstep := next_at_double_prime hp hlast hpfree
      by_cases hmem : 2*p-2 ∈ terms (n+1)
      · rw [if_pos hmem] at hstep
        left
        refine ⟨hnext.trans hstep, ?_⟩
        have hq : 3*p ∉ terms (n+2) := by
          intro hx
          rcases List.mem_append.mp hx with h | h
          · exact htrfree h
          · have heq := (List.mem_singleton.mp h).trans hstep
            omega
        have hlastp : (terms (n+2)).getLastD 0 = p := by
          simpa only [terms, List.getLastD_concat] using hstep
        have hhit := next_triple_prime hp hlastp
          (mem_history_mono (Nat.le_succ (n+1)) (hlast ▸ last_mem_history (n+1))) hq
        exact (a_add_two_eq_last (n+3)).trans (by
          simpa only [terms, List.getLastD_concat] using hhit)
      · rw [if_neg hmem] at hstep
        right
        refine ⟨?_, hnext.trans hstep⟩
        let x := (terms n).getLastD 0
        have hxmem : x ∈ terms n := last_mem_history n
        have hg : 1 < (2*p).gcd x := (powpred_direction hn (by omega)).elim
          (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
        have heven : Even x := by
          by_contra h
          have hcop := (Nat.not_even_iff_odd.mp h).coprime_two_right.mul_right
            (hp.coprime_iff_not_dvd.mpr (clear x hxmem)).symm
          exact (Nat.ne_of_gt hg) hcop.symm.gcd_eq_one
        have hdown : 2*p < x := by
          by_contra! hle
          have hneq : x ≠ 2*p := fun h => hf (h ▸ hxmem)
          have hup : x < next (terms n) := hn ▸ lt_of_le_of_ne hle hneq
          have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega : 0 < 2*p-2))
            (Nat.dvd_gcd heprev.two_dvd heven.two_dvd)
          have hg' : 1 < (2*p-2).gcd x := by omega
          have hused := mem_before_upward_step n (2*p-2) (by omega) hg' hup (by omega)
          exact hmem (mem_history_mono (Nat.le_succ n) hused)
        have hsrc := descending_even_step heven (hn ▸ hdouble) (hn ▸ hdown)
        rw [show n+3-1 = n+2 by omega, a_add_two_eq_last]
        simpa only [hn] using hsrc

private theorem even_record_predecessor (P : Set ℕ) (N : ℕ)
    (htail : ∀ n ≥ N, Odd ((terms n).getLastD 0) → Even (next (terms n)) →
      ∃ p ∈ P, next (terms n)+3 = 3*p) :
    ∃ C, ∀ R, WasEvenRecord R → C ≤ R →
      (∃ p ∈ P, R+3 = 3*p) ∨ WasEvenRecord (R-2) := by
  refine ⟨(terms N).sum+5, ?_⟩
  rintro R ⟨he, t, hm, hmax⟩ hbig
  rcases mem_history_index hm with h | ⟨i, hit, hi⟩
  · omega
  have hiN : N < i := by
    by_contra! h
    have hold := mem_history_mono h (last_mem_history i)
    rw [hi] at hold
    have := List.le_sum_of_mem hold
    omega
  cases i with
  | zero => omega
  | succ k =>
    have hn : next (terms k) = R := by simpa only [terms, List.getLastD_concat] using hi
    rcases Nat.even_or_odd ((terms k).getLastD 0) with hEven | hOdd
    · right
      have hrn : R ∉ terms k := hn ▸ (next_fresh (history_wellformed k).1).2
      have hprior (v : ℕ) (hv : v ∈ terms k) (heven : Even v) : v ≤ R-2 := by
        have hle := hmax v (mem_history_mono (by omega : k ≤ t) hv) heven
        have hne : v ≠ R := fun eq => hrn (eq ▸ hv)
        obtain ⟨b, hb⟩ := heven
        obtain ⟨a, ha⟩ := he
        omega
      have hpriorlast := hprior _ (last_mem_history k) hEven
      have hpredEven : Even (R-2) := by
        obtain ⟨a, ha⟩ := he
        exact ⟨a-1, by omega⟩
      have hpred : R-2 ∈ terms k := by
        apply mem_before_upward_step k (R-2) (by omega) _ (hn ▸ (by omega)) (hn ▸ (by omega))
        apply lt_of_lt_of_le (by decide : 1 < 2)
        apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < R-2))
        exact Nat.dvd_gcd (even_iff_two_dvd.mp hpredEven) (even_iff_two_dvd.mp hEven)
      exact ⟨hpredEven, k, hpred, hprior⟩
    · left
      simpa only [hn] using htail k (by omega) hOdd (hn ▸ he)

private theorem even_records_of_prime_events {p : ℕ} (hodd : Odd p) (h5 : 5 ≤ p)
    (hdouble : ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p)
    (htriple : ∃ m, (terms m).getLastD 0 = 3*p ∧ next (terms m) = 3*p-3 ∧
      ∀ v ∈ terms m, Even v → v < 3*p-3) :
    WasEvenRecord (2*p-2) ∧ WasEvenRecord (3*p-3) := by
  constructor
  · obtain ⟨n, hn, hn'⟩ := hdouble
    have hprev : 2*(p-1) ∈ terms n := by
      by_contra hmissing
      have h := next_even_pred (show 0 < p-1 by omega)
        (show (terms n).getLastD 0 = 2*(p-1+1) by omega) hmissing
      omega
    rcases mem_history_index hprev with h | ⟨i, hin, hi⟩
    · omega
    have hlt : i < n := by
      by_contra! h
      have eq : i = n := by omega
      rw [eq, hn] at hi
      omega
    have habs : 2*p ∉ terms i := by
      intro h
      rcases mem_history_index h with h | ⟨j, hj, hj'⟩
      · omega
      · have := last_injective (hj'.trans hn.symm)
        omega
    refine ⟨⟨p-1, by omega⟩, i, ?_, ?_⟩
    · have h := last_mem_history i
      rw [hi] at h
      simpa only [Nat.mul_sub, Nat.mul_one] using h
    · intro v hv hev
      by_contra! h
      obtain ⟨a, ha⟩ := hev
      have hne : v ≠ 2*p := fun eq => habs (eq ▸ hv)
      obtain ⟨c, hc, hpc, _⟩ := even_gap_current (show 0 < p by omega)
        (show p < a by omega) (show 2*a ∈ terms i by simpa only [two_mul, ← ha] using hv) habs
      omega
  · obtain ⟨m, _, hnext, hmax⟩ := htriple
    obtain ⟨a, ha⟩ := hodd
    refine ⟨⟨3*a, by omega⟩, m+1, List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm)), ?_⟩
    intro v hv he
    rcases List.mem_append.mp hv with hv | hv
    · exact (hmax v hv he).le
    · exact ((List.mem_singleton.mp hv).trans hnext).le

/-- Two consecutive decrements from a large even record would give three
records in consecutive residue classes modulo three. -/
private theorem prime_parents_of_even_records (E P : Set ℕ) (C : ℕ)
    (hbase : ∀ R ∈ E, C ≤ R → Even R ∧ (R+2)%3 ≠ 0 ∧
      (8 ∣ R+2 → ∃ j : ℕ, R+2 = 2^j))
    (horigin : ∀ R ∈ E, C ≤ R → (∃ r ∈ P, R+3 = 3*r) ∨ R-2 ∈ E)
    (hprimeRecords : ∀ p ∈ P, C ≤ p → 2*p-2 ∈ E ∧ 3*p-3 ∈ E) :
    ∃ D : ℕ, C ≤ D ∧
      (∀ p ∈ P, D ≤ p → ∃ r ∈ P, r < p ∧ (2*p = 3*r-1 ∨ 2*p = 3*r+1)) ∧
      (∀ p ∈ P, D ≤ p → p%8 = 3 → ∃ j : ℕ, 3*p-1 = 2^j) := by
  refine ⟨C+5, by omega, ?_, ?_⟩
  · intro p hp hlarge
    have hR := (hprimeRecords p hp (by omega)).1
    rcases horigin _ hR (by omega) with ⟨r, hr, he⟩ | hR'
    · exact ⟨r, hr, by omega, Or.inl (by omega)⟩
    rcases horigin _ hR' (by omega) with ⟨r, hr, he⟩ | hR''
    · exact ⟨r, hr, by omega, Or.inr (by omega)⟩
    have h0 := (hbase _ hR (by omega)).2.1
    have h1 := (hbase _ hR' (by omega)).2.1
    have h2 := (hbase _ hR'' (by omega)).2.1
    let u := 2*p-2-2-2+2
    have u0 : u+4 = 2*p-2+2 := by dsimp [u]; omega
    have u1 : u+2 = 2*p-2-2+2 := by dsimp [u]; omega
    have hu := Nat.mod_lt u (by decide : 0 < 3)
    rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with h | h | h
    · exact (h2 h).elim
    · apply (h1 ?_).elim
      rw [← u1, Nat.add_mod, h]
    · apply (h0 ?_).elim
      rw [← u0, Nat.add_mod, h]
  · intro p hp hlarge h3
    have hR := (hprimeRecords p hp (by omega)).2
    obtain ⟨j, hj⟩ := (hbase _ hR (by omega)).2.2 (by omega)
    exact ⟨j, by omega⟩

private theorem no_infinite_prime_chain (p : ℕ → ℕ) (hp : ∀ n, (p n).Prime)
    (hsize : ∀ n, 11 ≤ p n)
    (hstep : ∀ n, 2*p (n+1) = 3*p n-1 ∨ 2*p (n+1) = 3*p n+1)
    (hpow : ∀ n, p n % 8 = 3 → ∃ j : ℕ, 3*p n-1 = 2^j)
    (hfive : ∀ n, p n % 5 ≠ 2) : False := by
  have residues (j : ℕ) :
      2^j % 15 = 1 ∨ 2^j % 15 = 2 ∨ 2^j % 15 = 4 ∨ 2^j % 15 = 8 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h | h <;> rw [h] <;> decide
  have odd (n : ℕ) : p n % 2 = 1 := by
    obtain ⟨a, ha⟩ := (hp n).odd_of_ne_two (by have := hsize n; omega)
    omega
  have no3 (n : ℕ) : p n % 8 ≠ 3 := by
    intro h3
    obtain ⟨j, hj⟩ := hpow n h3
    have hs := hstep n
    have hn := odd (n+1)
    have hbig := hsize (n+1)
    have hbig' := hsize n
    have h5 := hfive (n+1)
    have hnd {d : ℕ} (hd : d ≠ 1) (hsmall : d < p (n+1)) : ¬d ∣ p (n+1) :=
      fun h => hsmall.ne (((Nat.dvd_prime (hp _)).mp h).resolve_left hd)
    have hnd3 := hnd (by decide : 3 ≠ 1) (by omega)
    have hnd5 := hnd (by decide : 5 ≠ 1) (by omega)
    cases j with
    | zero => simp only [pow_zero] at hj; omega
    | succ j =>
      rw [pow_succ] at hj
      have he : p (n+1) = 2^j+1 := by omega
      rcases residues j with h | h | h | h <;> omega
  have never (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
      (hrec : ∀ n, 2*b (n+1) = 3*b n) : False := by
    apply not_strictAnti_of_wellFoundedLT (fun n => padicValNat 2 (b n))
    apply strictAnti_nat_of_succ_lt
    intro n
    have hv := congrArg (padicValNat 2) (hrec n)
    rw [padicValNat.mul (by decide) (hpos _).ne', padicValNat.mul (by decide) (hpos _).ne',
      padicValNat.self (by decide : 1 < 2),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] at hv
    omega
  have plus (n : ℕ) (hn : p n % 4 = 3) :
      2*p (n+1) = 3*p n+1 ∧ p (n+1) % 4 = 3 := by
    have := odd (n+1)
    have := no3 n
    rcases hstep n with h | h <;> omega
  by_cases h : ∃ n, p n % 4 = 3
  · obtain ⟨n, hn⟩ := h
    have hall (k : ℕ) : p (n+k) % 4 = 3 := by
      induction k with
      | zero => simpa using hn
      | succ k ih => exact (plus (n+k) ih).2
    apply never (fun k => p (n+k)+1) (by intro k; omega)
    intro k
    have := (plus (n+k) (hall k)).1
    change 2*(p (n+k+1)+1) = 3*(p (n+k)+1)
    omega
  · push Not at h
    apply never (fun n => p n-1) (by intro n; have := hsize n; omega)
    intro n
    have := h n
    have := odd n
    have := odd (n+1)
    have := hsize n
    have := hsize (n+1)
    change 2*(p (n+1)-1) = 3*(p n-1)
    rcases hstep n with hs | hs <;> omega

private theorem no_unbounded_prime_parents (P : Set ℕ) (C : ℕ)
    (hunbounded : ∀ B, ∃ p ∈ P, B < p) (hprime : ∀ p ∈ P, p.Prime)
    (hfive : ∀ p ∈ P, C ≤ p → p % 5 ≠ 2)
    (hpow : ∀ p ∈ P, C ≤ p → p % 8 = 3 → ∃ j : ℕ, 3*p-1 = 2^j)
    (hparent : ∀ p ∈ P, C ≤ p →
      ∃ r ∈ P, r < p ∧ (2*p = 3*r-1 ∨ 2*p = 3*r+1)) : False := by
  classical
  let T := max C 11
  have hC : C ≤ T := le_max_left _ _
  have h11 : 11 ≤ T := le_max_right _ _
  let child (r p : ℕ) : Prop := T ≤ r ∧ r ∈ P ∧ p ∈ P ∧ r < p ∧
    (2*p = 3*r-1 ∨ 2*p = 3*r+1)
  have wf : WellFounded (fun p r => child r p) := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hs (n : ℕ) : child (f n) (f (n+1)) := hf n
    exact no_infinite_prime_chain f (fun n => hprime _ (hs n).2.1)
      (fun n => h11.trans (hs n).1) (fun n => (hs n).2.2.2.2)
      (fun n => hpow _ (hs n).2.1 (hC.trans (hs n).1))
      (fun n => hfive _ (hs n).2.1 (hC.trans (hs n).1))
  have unique {r p q : ℕ} (hp : child r p) (hq : child r q) : p = q := by
    obtain ⟨hr, _, hpP, hrp, hstep⟩ := hp
    obtain ⟨_, _, hqP, hrq, hstep'⟩ := hq
    obtain ⟨i, hi⟩ := (hprime p hpP).odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := (hprime q hqP).odd_of_ne_two (by omega)
    omega
  have cap (r : ℕ) : ∃ b, ∀ x, Relation.ReflTransGen child r x → x ≤ b := by
    induction r using wf.induction with
    | h r ih =>
      by_cases hchild : ∃ p, child r p
      · obtain ⟨p, hp⟩ := hchild
        obtain ⟨b, hb⟩ := ih p hp
        refine ⟨max r b, fun x hx => ?_⟩
        rcases hx.cases_head with he | ⟨q, hq, hqx⟩
        · exact he ▸ le_max_left _ _
        · obtain rfl := unique hp hq
          exact (hb _ hqx).trans (le_max_right _ _)
      · refine ⟨r, fun x hx => ?_⟩
        rcases hx.cases_head with he | ⟨q, hq, _⟩
        · exact he.ge
        · exact (hchild ⟨q, hq⟩).elim
  have rooted (p : ℕ) (hp : p ∈ P) :
      ∃ r ≤ 3*T, Relation.ReflTransGen child r p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases hsmall : p ≤ 3*T
      · exact ⟨p, hsmall, .refl⟩
      · obtain ⟨q, hq, hqp, hs⟩ := hparent p hp (by omega)
        obtain ⟨r, hr, hrq⟩ := ih q hqp hq
        exact ⟨r, hr, hrq.tail ⟨by omega, hq, hp, hqp, hs⟩⟩
  choose bound hbound using cap
  obtain ⟨p, hp, hbig⟩ := hunbounded ((Finset.range (3*T+1)).sup bound)
  obtain ⟨r, hr, hpath⟩ := rooted p hp
  exact hbig.not_ge ((hbound r p hpath).trans
    (Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))))

/-- The tail cannot consist entirely of even numbers and isolated prime
    transitions of the form 2p, p, 3p, 3p-3. -/
private theorem prime_tail_impossible (T C : ℕ)
    (heven : ∀ n ≥ T, Even ((terms n).getLastD 0) → Odd (next (terms n)) →
      (next (terms n)).Prime ∧ (terms n).getLastD 0 = 2*next (terms n))
    (hrecord : ∀ n ≥ T, Odd ((terms n).getLastD 0) → Even (next (terms n)) →
      ∃ p ∈ occurringPrimes, next (terms n)+3 = 3*p)
    (hcomp : ∀ n ≥ T, Odd ((terms n).getLastD 0) → ¬ ((terms n).getLastD 0).Prime →
      ∃ p ∈ occurringPrimes, (terms n).getLastD 0 = 3*p)
    (hevents : ∀ p ≥ C, p ∈ occurringPrimes →
      WasEvenRecord (2*p-2) ∧ WasEvenRecord (3*p-3)) : False := by
  let B := (terms T).sum+15
  have hmiss (v : ℕ) (hbig : B < v) (ho : Odd v) (h5 : 5 ∣ v) (i : ℕ) : v ∉ terms i := by
    intro hm
    have hv15 : 15 < v := by dsimp [B] at hbig; omega
    rcases mem_history_index hm with h | ⟨n, _, hlast⟩
    · omega
    have hlate : T ≤ n := by
      by_contra! h
      have hbound := List.le_sum_of_mem
        (mem_history_mono h.le (hlast ▸ last_mem_history n))
      change v ≤ (terms T).sum at hbound
      dsimp [B] at hbig; omega
    have hnprime : ¬ v.Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp h5 with h | h <;> omega
    obtain ⟨p, hp, hval⟩ := hcomp n hlate (hlast ▸ ho) (hlast ▸ hnprime)
    have hd : 5 ∣ 3*p := hval ▸ hlast ▸ h5
    have hp5 := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_left (by decide)
    rcases (Nat.dvd_prime hp.1).mp hp5 with h | h <;> omega
  obtain ⟨C₁, hprev⟩ := even_record_predecessor occurringPrimes T hrecord
  let L := C + C₁ + 20*(B+1)^2 + B + 5
  have hlim : C + C₁ + 20*(B+1)^2 + B + 5 = L := rfl
  let E : Set ℕ := {R | WasEvenRecord R}
  have hbase (R : ℕ) (hr : R ∈ E) (hlarge : L ≤ R) :
      Even R ∧ (R+2)%3 ≠ 0 ∧ (8 ∣ R+2 → ∃ j : ℕ, R+2=2^j) := by
    obtain ⟨he, n, hm, hmax⟩ := hr
    have hlate : T ≤ n := by
      by_contra! h
      have hle := List.le_sum_of_mem (mem_history_mono h.le hm)
      have hB : (terms T).sum < B := by dsimp [B]; omega
      omega
    exact ⟨he, even_record_base_constraints hmiss heven hlate (by omega) he hm hmax⟩
  obtain ⟨D, hLD, hparent, hpow⟩ :=
    prime_parents_of_even_records E occurringPrimes L hbase
      (fun R hR hL => hprev R hR (by omega))
      (fun p hp hL => hevents p (by omega) hp)
  apply no_unbounded_prime_parents occurringPrimes D _ (fun p hp => hp.1) _ hpow hparent
  · intro U
    obtain ⟨p, hUp, hp, hocc⟩ := prime_terms_unbounded U
    exact ⟨p, ⟨hp, hocc⟩, hUp⟩
  · intro p hp hDp hmod
    have ho := hp.1.odd_of_ne_two (by omega)
    have h5 : 5 ∣ p-2 := by omega
    obtain ⟨n, hlast⟩ := index_of_occurrence (x := 3*(p-2)) (by omega)
      (triple_sub_six_of_prime_occurs hp.1 ho h5 hp.2)
    have hvodd : Odd (3*(p-2)) := by obtain ⟨s, hs⟩ := ho; exact ⟨3*(s-1)+1, by omega⟩
    exact hmiss _ (by omega) hvodd (h5.trans (dvd_mul_left _ 3)) n (hlast ▸ last_mem_history n)

private theorem tail_prime_pulse {N : ℕ}
    (hentry : ∀ i ≥ N, Odd (next (terms i)) → ¬ (next (terms i)).Prime →
      ((terms i).getLastD 0).Prime) :
    ∃ C : ℕ, ∀ p ≥ C, p.Prime → ∀ n, next (terms n) = p →
      (terms n).getLastD 0 = 2*p ∧ next (terms (n+1)) = 3*p := by
  obtain ⟨J, hJ⟩ := last_eventually_gt 3
  let M := max J N
  refine ⟨(terms (M+1)).sum + 5, ?_⟩
  intro p hlarge hp n hn
  have hp3 : 3 < p := by omega
  have hopp := hp.odd_of_ne_two (by omega)
  have hop : Odd (3*p) := (show Odd (3:ℕ) by decide).mul hopp
  have hcmp : ¬ (3*p).Prime := Nat.not_prime_mul (by decide) (by omega)
  have hpnew : p ∉ terms n := hn ▸ (next_fresh (history_wellformed n).1).2
  have hfree : 3*p ∉ terms n := by
    intro hthree
    rcases mem_history_index hthree with h1 | ⟨i, hin, hi⟩
    · omega
    have hiM : M+1 < i := by
      by_contra! hsmall
      have ht := List.le_sum_of_mem (mem_history_mono hsmall (hi ▸ last_mem_history i))
      omega
    cases i with
    | zero => omega
    | succ j =>
      have hj : next (terms j) = 3*p := by simpa only [terms, List.getLastD_concat] using hi
      let q := (terms j).getLastD 0
      have qgt : 3 < q := hJ j (le_trans (Nat.le_max_left J N) (by omega : M ≤ j))
      have hq : q.Prime := hentry j (le_trans (Nat.le_max_right J N) (by omega : M ≤ j))
        (hj ▸ hop) (hj ▸ hcmp)
      have hg : 1 < (3*p).gcd q :=
        (powpred_direction hj (by omega)).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
      have hd := prime_divides_of_gcd hq hg
      rcases hq.dvd_or_dvd hd with h3 | hqp
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
      · have eqp : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left (by omega)
        exact hpnew (mem_history_mono (show j ≤ n by omega) (eqp ▸ last_mem_history j))
  let x := (terms n).getLastD 0
  have hm := below_of_next_prime hp (history_wellformed n).1 hn
  obtain ⟨hr, _, _, hg⟩ := Finset.mem_filter.mp hm
  have hpx : p < x := Finset.mem_range.mp hr
  have hd : p ∣ x := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm] using hg)
  have hlt : x < 3*p := by
    by_contra! h
    have hne : x ≠ 3*p := fun he => hfree (he ▸ last_mem_history n)
    have hgc : 1 < (3*p).gcd x := hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left x (by omega)) (Nat.dvd_gcd (dvd_mul_left p 3) hd))
    have hcan : 3*p ∈ below (terms n) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by change 3*p < x; omega), by omega, hfree, hgc⟩
    have hle := Finset.le_sup (f := id) hcan
    change 3*p ≤ (below (terms n)).sup id at hle
    rw [next, if_pos ⟨_, hm⟩] at hn
    omega
  have hd1 := Nat.le_of_dvd (show 0 < x-p by omega) (Nat.dvd_sub hd (dvd_refl p))
  have heq : x = 2*p := by
    by_contra hne
    have := Nat.le_of_dvd (show 0 < x-2*p by omega) (Nat.dvd_sub hd (dvd_mul_left p 2))
    omega
  refine ⟨heq, next_triple_prime hp (by simpa only [terms, List.getLastD_concat] using hn) ?_ ?_⟩
  · exact mem_history_mono (Nat.le_succ n) (heq ▸ last_mem_history n)
  · intro h
    rcases List.mem_append.mp h with hh | hh
    · exact hfree hh
    · have := List.mem_singleton.mp hh
      omega

private theorem late_prime_shapes {N : ℕ}
    (hdown : ∀ i ≥ N, Odd ((terms i).getLastD 0) → ¬ ((terms i).getLastD 0).Prime →
      next (terms i) < (terms i).getLastD 0)
    (hno : ∀ i ≥ N, Odd ((terms i).getLastD 0) → ¬ (next (terms i)).Prime) :
    ∃ T C : ℕ,
      (∀ n ≥ T, Even ((terms n).getLastD 0) → Odd (next (terms n)) →
        (next (terms n)).Prime ∧ (terms n).getLastD 0 = 2*next (terms n)) ∧
      (∀ n ≥ T, Odd ((terms n).getLastD 0) → Even (next (terms n)) →
        ∃ p ∈ occurringPrimes, next (terms n)+3 = 3*p) ∧
      (∀ n ≥ T, Odd ((terms n).getLastD 0) → ¬ ((terms n).getLastD 0).Prime →
        ∃ p ∈ occurringPrimes, (terms n).getLastD 0 = 3*p) ∧
      (∀ p ≥ C, p ∈ occurringPrimes →
        WasEvenRecord (2*p-2) ∧ WasEvenRecord (3*p-3)) := by
  let s (i : ℕ) := (terms i).getLastD 0
  have shift (i : ℕ) : s (i+1) = next (terms i) := by simp only [s, terms, List.getLastD_concat]
  have entry (i : ℕ) (hi : N ≤ i) (ho : Odd (next (terms i))) (hc : ¬(next (terms i)).Prime) :
      (s i).Prime := (tail_odd_composite_prime_entry hdown hno hi ho hc).1
  obtain ⟨B, pulse⟩ := tail_prime_pulse entry
  obtain ⟨M, big⟩ := last_eventually_gt (B+5)
  let T := max N M+2
  have hNT : N+2 ≤ T := by dsimp [T]; omega
  have hMT : M+2 ≤ T := by dsimp [T]; omega
  have fromPrime (i : ℕ) (hM : M ≤ i) (hi : 0 < i) (hp : (s i).Prime) :
      next (terms i) = 3*s i := by
    cases i with
    | zero => omega
    | succ j =>
      exact (pulse _ (by have hb : B+5 < s (j+1) := big _ hM; omega) hp j (shift j).symm).2
  have composite (i : ℕ) (hi : T ≤ i) (ho : Odd (s i)) (hc : ¬(s i).Prime) :
      ∃ p ∈ occurringPrimes, s i = 3*p := by
    cases i with
    | zero => omega
    | succ j =>
      have hp := entry j (by omega) (shift j ▸ ho) (shift j ▸ hc)
      exact ⟨s j, ⟨hp, occurs_of_mem (last_mem_history j)⟩,
        (shift j).trans (fromPrime j (by omega) (by omega) hp)⟩
  refine ⟨T, B+(terms N).sum+5, ?_, ?_, composite, ?_⟩
  · intro n hn he ho
    have hb : B+5 < s n := big n (by omega)
    have hp : (next (terms n)).Prime := by
      by_contra hc
      have hprime := entry n (by omega) ho hc
      have hodd := hprime.odd_of_ne_two (by omega)
      exact (Nat.not_even_iff_odd.mpr hodd) he
    have hbn : B+5 < s (n+1) := big _ (by omega)
    rw [shift] at hbn
    exact ⟨hp, (pulse _ (by omega) hp n rfl).1⟩
  · intro n hn ho he
    have hc : ¬ (s n).Prime := by
      intro hp
      have hs := fromPrime n (by omega) (by omega) hp
      exact (Nat.not_even_iff_odd.mpr ((by decide : Odd (3:ℕ)).mul ho)) (hs ▸ he)
    obtain ⟨p, hpP, hx⟩ := composite n hn ho hc
    have hp : p.Prime := hpP.1
    have hopp : Odd p := hp.odd_of_ne_two (by
      intro heq
      obtain ⟨u, hu⟩ := ho
      change s n = _ at hu
      omega)
    have hs := (record_after_late_triple (by omega : N ≤ n) hp hopp hx hdown hno entry).1
    exact ⟨p, hpP, by have := hp.two_le; omega⟩
  · intro p hlarge hpP
    have hp : p.Prime := hpP.1
    have ho := hp.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := index_of_occurrence hp.one_lt hpP.2
    have hjN : N < j := by
      by_contra! h
      have hm := mem_history_mono h (last_mem_history j)
      rw [hj] at hm
      have := List.le_sum_of_mem hm
      omega
    cases j with
    | zero => omega
    | succ i =>
      have hin : next (terms i) = p := (shift i).symm.trans hj
      obtain ⟨h2, h3⟩ := pulse p (by omega) hp i hin
      have hx : (terms (i+2)).getLastD 0 = 3*p := (shift (i+1)).trans h3
      have hrec := record_after_late_triple (by omega : N ≤ i+2) hp ho hx hdown hno entry
      exact even_records_of_prime_events ho (by omega) ⟨i, h2, hin⟩ ⟨i+2, hx, hrec⟩

/-- Every tail has an ascent from an odd composite or a descent from an odd
term to a prime. -/
theorem odd_composite_ascent_or_odd_prime_descent (N : ℕ) :
    (∃ n ≥ N, Odd ((terms n).getLastD 0) ∧ ¬ ((terms n).getLastD 0).Prime ∧
      (terms n).getLastD 0 < next (terms n)) ∨
    (∃ n ≥ N, Odd ((terms n).getLastD 0) ∧ (next (terms n)).Prime ∧
      next (terms n) < (terms n).getLastD 0) := by
  by_contra h
  have hdown (n : ℕ) (hn : N ≤ n) (ho : Odd ((terms n).getLastD 0))
      (hc : ¬ ((terms n).getLastD 0).Prime) : next (terms n) < (terms n).getLastD 0 := by
    have hf := (next_fresh (history_wellformed n).1).2
    have hne : next (terms n) ≠ (terms n).getLastD 0 :=
      fun he => hf (he ▸ last_mem_history n)
    by_contra! hle
    exact h (Or.inl ⟨n, hn, ho, hc, lt_of_le_of_ne hle hne.symm⟩)
  have hno (n : ℕ) (hn : N ≤ n) (ho : Odd ((terms n).getLastD 0))
      (hp : (next (terms n)).Prime) : False := by
    have hb := below_of_next_prime hp (history_wellformed n).1 rfl
    exact h (Or.inr ⟨n, hn, ho, hp, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩)
  obtain ⟨T, C, heven, hrecord, hcomp, hevents⟩ := late_prime_shapes hdown hno
  exact prime_tail_impossible T C heven hrecord hcomp hevents

private theorem grid_of_odd_composite_ascent {L B n : ℕ}
    (hlarge : (L+3)*(B+1) ≤ (terms n).getLastD 0)
    (ho : Odd ((terms n).getLastD 0)) (hc : ¬ ((terms n).getLastD 0).Prime)
    (hu : (terms n).getLastD 0 < next (terms n)) :
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ L ∧ ∃ u : ℕ, B < u ∧
      ∀ z : ℕ, u ≤ z → z ≤ q*u → q ∣ z → ∃ t, 1 ≤ t ∧ a t = z := by
  let x := (terms n).getLastD 0
  let q := x.minFac
  have hx : 2 ≤ x := (history_wellformed n).1
  have hq : q.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hqx : q ∣ x := Nat.minFac_dvd _
  have hqo : Odd q := ho.of_dvd_nat hqx
  have cover {z : ℕ} (hz : 0 < z) (hle : z ≤ x) (hd : q ∣ z) :
      ∃ t, 1 ≤ t ∧ a t = z := by
    have hg : 1 < z.gcd x := hq.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz) (Nat.dvd_gcd hd hqx))
    exact occurs_of_mem (mem_before_upward_step n z hz hg hu (hle.trans_lt hu))
  rcases lt_or_ge L q with h | h
  · left
    refine ⟨q, hq, hqo, h, ?_⟩
    intro j hj hjL
    have hs : q*q ≤ x := by
      simpa only [q, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < x) hc
    exact cover (Nat.mul_pos hj hq.pos) ((Nat.mul_le_mul_right q (hjL.trans h.le)).trans hs)
      (dvd_mul_left q j)
  · right
    refine ⟨q, hq, hqo, h, B+1, by omega, ?_⟩
    intro z hz hle hd
    have hbound := Nat.mul_le_mul_right (B+1) (show q ≤ L+3 by omega)
    exact cover (by omega) (hle.trans (hbound.trans hlarge)) hd

private theorem grid_of_odd_prime_entry {L B n p : ℕ} (hlarge : max L B < p)
    (hp : p.Prime) (ho : Odd ((terms n).getLastD 0)) (hn : next (terms n) = p) :
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧ ∀ j : ℕ, 0 < j → j ≤ L →
      ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ L ∧ ∃ u : ℕ, B < u ∧
      ∀ z : ℕ, u ≤ z → z ≤ q*u → q ∣ z → ∃ t, 1 ≤ t ∧ a t = z := by
  let x := (terms n).getLastD 0
  have hm := below_of_next_prime hp (history_wellformed n).1 hn
  obtain ⟨hr, _, _, hg⟩ := Finset.mem_filter.mp hm
  have hpx : p < x := Finset.mem_range.mp hr
  have hdiv : p ∣ x := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm] using hg)
  obtain ⟨m, hmul⟩ := hdiv
  have hm1 : 1 < m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left p h
    rw [Nat.mul_one, ← hmul] at hle
    omega
  have hmd : m ∣ x := by rw [hmul]; exact dvd_mul_left _ _
  have hom : Odd m := ho.of_dvd_nat hmd
  have cover {z d : ℕ} (hd : 1 < d) (hdx : d ∣ x) (hdz : d ∣ z)
      (hlo : p ≤ z) (hhi : z ≤ x) : ∃ t, 1 ≤ t ∧ a t = z := by
    have hz : 0 < z := hp.pos.trans_le hlo
    have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hz) (Nat.dvd_gcd hdz hdx)
    exact occurs_of_downward_step n z hz (hd.trans_le hgc) (hn ▸ hlo) hhi
  by_cases hLm : L ≤ m
  · left
    refine ⟨p, hp, ho.of_dvd_nat (show p ∣ x from ⟨m, hmul⟩), by omega, ?_⟩
    intro j hj hjL
    apply cover hp.one_lt ⟨m, hmul⟩ (dvd_mul_left p j)
    · simpa using Nat.mul_le_mul_right p hj
    · rw [hmul, Nat.mul_comm p m]
      exact Nat.mul_le_mul_right p (hjL.trans hLm)
  · right
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hqm : q ∣ m := Nat.minFac_dvd _
    have hqle := Nat.le_of_dvd (show 0 < m by omega) hqm
    refine ⟨q, hq, hom.of_dvd_nat hqm, by omega, p, by omega, ?_⟩
    intro z hlo hhi hqz
    apply cover hq.one_lt (hqm.trans hmd) hqz hlo
    rw [hmul, Nat.mul_comm p m]
    exact hhi.trans (Nat.mul_le_mul_right p hqle)

private theorem prime_multiple_in_interval {d B u : ℕ} (hd : 0 < d)
    (hu : (B+3)*d < u) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ B < r ∧ u ≤ d*r ∧ d*r ≤ 3*u := by
  have hn : B+3 ≤ u/d := (Nat.le_div_iff_mul_le hd).mpr hu.le
  obtain ⟨r, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (u/d) (by omega)
  refine ⟨r, hp, hp.odd_of_ne_two (by omega), by omega, ?_, ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hd).mp hlow
    simpa only [Nat.mul_comm r d] using h.le
  · calc
      d*r ≤ d*(2*(u/d)) := Nat.mul_le_mul_left d hhigh
      _ = 2*(u/d*d) := by ring
      _ ≤ 2*u := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self u d)
      _ ≤ 3*u := by omega

/-- Either arbitrarily large primes supply arbitrarily long initial segments of their
    multiples, or one fixed odd prime supplies every multiple in arbitrarily high
    intervals [u, q*u], where q is that prime. -/
theorem prime_dilates_or_wide_prime_intervals :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    (∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ B : ℕ, ∃ u : ℕ, B < u ∧
      ∀ z : ℕ, u ≤ z → z ≤ q*u → q ∣ z → ∃ t, 1 ≤ t ∧ a t = z) := by
  classical
  let dilates (L : ℕ) := ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
    ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r
  let covered (q u : ℕ) := ∀ z : ℕ, u ≤ z → z ≤ q*u → q ∣ z →
    ∃ t, 1 ≤ t ∧ a t = z
  by_cases hall : ∀ L, dilates L
  · exact Or.inl hall
  right
  obtain ⟨L, hL⟩ := Classical.not_forall.mp hall
  by_contra hno
  have bounded (q : ℕ) : ∃ b : ℕ, q.Prime → Odd q →
      ∀ u : ℕ, b < u → ¬covered q u := by
    by_cases hq : q.Prime ∧ Odd q
    · have h : ¬∀ b : ℕ, ∃ u : ℕ, b < u ∧ covered q u :=
        fun hu => hno ⟨q, hq.1, hq.2, hu⟩
      obtain ⟨b, hb⟩ := Classical.not_forall.mp h
      exact ⟨b, fun _ _ u hu hcov => hb ⟨u, hu, hcov⟩⟩
    · exact ⟨0, fun hp ho => (hq ⟨hp, ho⟩).elim⟩
  choose b hb using bounded
  let B := (Finset.range (L+1)).sup b
  obtain ⟨N, hN⟩ := last_eventually_gt (max L ((L+3)*(B+1)))
  have step : dilates L ∨ ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ L ∧
      ∃ u : ℕ, B < u ∧ covered q u := by
    rcases odd_composite_ascent_or_odd_prime_descent N with
      ⟨n, hn, ho, hc, hu⟩ | ⟨n, hn, ho, hp, _⟩
    · have ht := hN n hn
      exact grid_of_odd_composite_ascent (by omega) ho hc hu
    · have ht : max L ((L+3)*(B+1)) < next (terms n) := by
        simpa only [terms, List.getLastD_concat] using hN (n+1) (by omega)
      have := Nat.le_mul_of_pos_left (B+1) (show 0 < L+3 by omega)
      exact grid_of_odd_prime_entry (by omega) hp ho rfl
  obtain ⟨q, hp, ho, hq, u, hu, hz⟩ := step.resolve_left hL
  have hbound : b q ≤ B := Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))
  exact hb q hp ho u (hbound.trans_lt hu) hz

/-- The fixed odd prime also supplies every multiple in the shorter intervals [u, 3u]. -/
theorem prime_dilates_or_prime_intervals :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    (∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ B : ℕ, ∃ u : ℕ, B < u ∧
      ∀ z : ℕ, u ≤ z → z ≤ 3*u → q ∣ z → ∃ t, 1 ≤ t ∧ a t = z) := by
  rcases prime_dilates_or_wide_prime_intervals with hdil | ⟨q, hp, ho, hgrid⟩
  · exact .inl hdil
  · refine .inr ⟨q, hp, ho, ?_⟩
    have hq : 3 ≤ q := by obtain ⟨i, hi⟩ := ho; have := hp.two_le; omega
    intro B
    obtain ⟨u, hu, hc⟩ := hgrid B
    exact ⟨u, hu, fun z hlo hhi => hc z hlo (hhi.trans (Nat.mul_le_mul_right u hq))⟩

private theorem power_multiple_in_wide_interval {k q B u : ℕ}
    (hk : 0 < k) (hq : 1 < q) (hu : k*q^B < u) :
    ∃ e, B < e ∧ u ≤ k*q^e ∧ k*q^e ≤ q*u ∧ q ∣ k*q^e := by
  let m := u/k
  have hpow : q^B ≤ m := (Nat.le_div_iff_mul_le hk).mpr (by simpa only [Nat.mul_comm k] using hu.le)
  have hm : m ≠ 0 := by have h : 0 < q^B := pow_pos (by omega) _; omega
  let j := Nat.log q m
  have hj : B ≤ j := (Nat.le_log_iff_pow_le hq hm).mpr hpow
  have hlo : u < q^(j+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_pow_succ_log_self hq m)
  have hbase : q^j*k ≤ u := (Nat.le_div_iff_mul_le hk).mp (Nat.pow_log_le_self q hm)
  refine ⟨j+1, by omega, by simpa only [Nat.mul_comm k] using hlo.le, ?_, ?_⟩
  · calc
      k*q^(j+1) = q*(q^j*k) := by rw [pow_succ]; ring
      _ ≤ q*u := Nat.mul_le_mul_left q hbase
  · rw [pow_succ, ← Nat.mul_assoc]
    exact dvd_mul_left q _

/-- Either arbitrarily large primes have arbitrarily long initial segments of
    multiples in the sequence, or one odd prime q supplies arbitrarily large
    exponents e with k*q^e in the sequence for every prescribed positive k. -/
theorem prime_dilates_or_power_multiples :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ k B : ℕ, 0 < k →
      ∃ e, B < e ∧ ∃ t, 1 ≤ t ∧ a t = k*q^e := by
  rcases prime_dilates_or_wide_prime_intervals with h | ⟨q, hq, ho, grid⟩
  · exact .inl h
  right
  refine ⟨q, hq, ho, ?_⟩
  intro k B hk
  obtain ⟨u, hu, hgrid⟩ := grid (k*q^B)
  obtain ⟨e, he, hlo, hhi, hd⟩ := power_multiple_in_wide_interval hk hq.one_lt hu
  exact ⟨e, he, hgrid _ hlo hhi hd⟩

private theorem prime_extension_in_wide_grid {k q : ℕ} (hk : 0 < k)
    (hq : q.Prime) (ho : Odd q) (hdiv : q ∣ k)
    (grid : ∀ B : ℕ, ∃ u : ℕ, B < u ∧
      ∀ z : ℕ, u ≤ z → z ≤ q*u → q ∣ z → ∃ t, 1 ≤ t ∧ a t = z)
    (B : ℕ) : ∃ r : ℕ, r.Prime ∧ Odd r ∧ B < r ∧ ∃ t, 1 ≤ t ∧ a t = k*r := by
  obtain ⟨u, hu, h⟩ := grid ((B+3)*k)
  obtain ⟨r, hr, hor, hlt, hl, hh⟩ := prime_multiple_in_interval hk hu
  have hthree : 3 ≤ q := by obtain ⟨v, hv⟩ := ho; have := hq.two_le; omega
  exact ⟨r, hr, hor, hlt, h _ hl (hh.trans (Nat.mul_le_mul_right u hthree))
    (dvd_mul_of_dvd_left hdiv r)⟩

/-- Every positive k occurs multiplied by an arbitrarily large power of one
    odd prime not dividing k. All prime exponents already present in k are preserved. -/
theorem coprime_prime_power_extensions (k B : ℕ) (hk : 0 < k) :
    ∃ r e : ℕ, r.Prime ∧ Odd r ∧ ¬r ∣ k ∧ 0 < e ∧ B < r^e ∧
      ∃ t, 1 ≤ t ∧ a t = k*r^e := by
  have fromPrime {r : ℕ} (hr : r.Prime) (ho : Odd r) (hlt : max k B < r)
      (hocc : ∃ t, 1 ≤ t ∧ a t = k*r) :
      ∃ r e : ℕ, r.Prime ∧ Odd r ∧ ¬r ∣ k ∧ 0 < e ∧ B < r^e ∧
        ∃ t, 1 ≤ t ∧ a t = k*r^e := by
    exact ⟨r, 1, hr, ho, fun h => (Nat.le_of_dvd hk h).not_gt (by omega),
      by decide, by simpa only [pow_one] using (show B < r by omega), by simpa using hocc⟩
  rcases prime_dilates_or_wide_prime_intervals with dil | ⟨q, hp, ho, grid⟩
  · obtain ⟨r, hr, hor, hlt, h⟩ := dil (max k B)
    exact fromPrime hr hor hlt (h k hk (le_max_left _ _))
  · by_cases hqk : q ∣ k
    · obtain ⟨r, hr, hor, hlt, hocc⟩ := prime_extension_in_wide_grid hk hp ho hqk grid (max k B)
      exact fromPrime hr hor hlt hocc
    · obtain ⟨u, hu, h⟩ := grid (k*q^B)
      obtain ⟨e, he, hl, hh, hd⟩ := power_multiple_in_wide_interval hk hp.one_lt hu
      have hB : B < q^e := (Nat.lt_pow_self hp.one_lt).trans_le (Nat.pow_le_pow_right hp.pos he.le)
      exact ⟨q, e, hp, ho, hqk, by omega, hB, h _ hl hh hd⟩

/-- Suppose k is missing. A sufficiently large occurrence of k*q^e must be
    entered and left on descents if even one positive multiple w of q is missing.
    Its successor is odd: the descending entry has already exhausted all lower evens. -/
private theorem power_extension_between_descents {n k q e w : ℕ}
    (hk : 1 < k) (ho : Odd k) (hoq : Odd q)
    (hkfree : ¬∃ t, 1 ≤ t ∧ a t = k) (hw : 0 < w) (hqw : q ∣ w)
    (hwfree : ¬∃ t, 1 ≤ t ∧ a t = w)
    (hlarge : max k w < k*q^e) (hn : next (terms n) = k*q^e) :
    k*q^e < (terms n).getLastD 0 ∧ next (terms (n+1)) < k*q^e ∧ Odd (next (terms (n+1))) := by
  have hx : (terms (n+1)).getLastD 0 = k*q^e := by
    simpa only [terms, List.getLastD_concat] using hn
  have down : k*q^e < (terms n).getLastD 0 := by
    rcases powpred_direction hn (by omega) with h | ⟨hup, hg⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : (k*q^e).gcd ((terms n).getLastD 0) ≠ 1)
    have hsrc := hd.trans (Nat.gcd_dvd_right _ _)
    have obstruct {v : ℕ} (hp : 0 < v) (hdv : r ∣ v) (hl : v < k*q^e) :
        ∃ t, 1 ≤ t ∧ a t = v := by
      apply occurs_of_upward_step n v hp _ (hn ▸ hup) (hn ▸ hl.le)
      exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp)
        (Nat.dvd_gcd hdv hsrc))
    rcases hr.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left _ _)) with h | h
    · exact (hkfree (obstruct (by omega) h (by omega))).elim
    · have hrq := hr.dvd_of_dvd_pow h
      exact (hwfree (obstruct hw (hrq.trans hqw) (by omega))).elim
  have hcan : k ∈ below (terms (n+1)) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨by omega, by omega, fun h => hkfree (occurs_of_mem h),
      by simpa only [Nat.gcd_eq_left (dvd_mul_right k _)] using hk⟩
  have hnext : next (terms (n+1)) ∈ below (terms (n+1)) := by
    rw [next, if_pos (show (below (terms (n+1))).Nonempty from ⟨k, hcan⟩)]
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨k, hcan⟩
  obtain ⟨hr, hpos, hfresh, _⟩ := Finset.mem_filter.mp hnext
  have hl := hx ▸ Finset.mem_range.mp hr
  obtain ⟨v, hm, hev, _, habove⟩ := even_witness_before_odd hn (ho.mul (hoq.pow)) (by omega)
  refine ⟨down, hl, Nat.not_even_iff_odd.mp fun he => hfresh ?_⟩
  exact even_prefix_at_odd (hx ▸ ho.mul (hoq.pow)) (mem_history_mono (Nat.le_succ n) hm)
    hev he hpos (hl.trans (habove down)).le

/-- One odd prime q works for all omitted odd k. Each such k either has arbitrarily
    large occurring multiples k*r with r prime, or is coprime to q. In the latter
    alternative the whole q-row occurs or arbitrarily high k*q^e lie between descents. -/
theorem missed_odd_prime_extensions :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ k : ℕ, 1 < k → Odd k → (¬∃ t, 1 ≤ t ∧ a t = k) →
      (∀ B : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ B < r ∧ ∃ t, 1 ≤ t ∧ a t = k*r) ∨
      (¬q ∣ k ∧ ((∀ w : ℕ, 0 < w → q ∣ w → ∃ t, 1 ≤ t ∧ a t = w) ∨
        ∀ B : ℕ, ∃ e n : ℕ, B < e ∧ next (terms n) = k*q^e ∧
          k*q^e < (terms n).getLastD 0 ∧ next (terms (n+1)) < k*q^e ∧ Odd (next (terms (n+1))))) := by
  classical
  rcases prime_dilates_or_wide_prime_intervals with dil | ⟨q, hp, hoq, grid⟩
  · refine ⟨3, by decide, by decide, ?_⟩
    intro k hk _ _
    left
    intro B
    obtain ⟨r, hr, hor, hl, hh⟩ := dil (max B k)
    exact ⟨r, hr, hor, by omega, hh k (by omega) (le_max_right _ _)⟩
  refine ⟨q, hp, hoq, ?_⟩
  intro k hk ho hmiss
  by_cases hd : q ∣ k
  · exact .inl (prime_extension_in_wide_grid (by omega) hp hoq hd grid)
  refine .inr ⟨hd, ?_⟩
  by_cases hall : ∀ w : ℕ, 0 < w → q ∣ w → ∃ t, 1 ≤ t ∧ a t = w
  · exact .inl hall
  right
  obtain ⟨w, hwbad⟩ := Classical.not_forall.mp hall
  obtain ⟨hw, hwbad⟩ := Classical.not_imp.mp hwbad
  obtain ⟨hqw, hwfree⟩ := Classical.not_imp.mp hwbad
  intro B
  obtain ⟨u, hu, hh⟩ := grid (max (k*q^B) (max k w+2))
  obtain ⟨e, he, hlo, hhi, heq⟩ := power_multiple_in_wide_interval (show 0 < k by omega) hp.one_lt
    (show k*q^B < u by omega)
  obtain ⟨n, hn⟩ := index_of_occurrence (by omega : 1 < k*q^e) (hh _ hlo hhi heq)
  cases n with
  | zero => change 2 = k*q^e at hn; omega
  | succ n =>
    have hstep : next (terms n) = k*q^e := by simpa only [terms, List.getLastD_concat] using hn
    exact ⟨e, n, he, hstep, power_extension_between_descents hk ho hoq hmiss hw hqw hwfree
      (by omega) hstep⟩

/-- One odd prime works for every positive k: the sequence assumes k*q*r for
    arbitrarily large odd primes r. -/
theorem uniform_prime_multiplier :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ k B : ℕ, 0 < k →
      ∃ r : ℕ, r.Prime ∧ Odd r ∧ B < r ∧ ∃ t, 1 ≤ t ∧ a t = k*q*r := by
  rcases prime_dilates_or_prime_intervals with hdil | ⟨q, hp, ho, hgrid⟩
  · refine ⟨3, by decide, by decide, ?_⟩
    intro k B hk
    obtain ⟨r, hp, ho, hr, h⟩ := hdil (max (k*3) B)
    exact ⟨r, hp, ho, by omega, h (k*3) (by omega) (le_max_left _ _)⟩
  · refine ⟨q, hp, ho, ?_⟩
    intro k B hk
    obtain ⟨u, hu, h⟩ := hgrid ((B+3)*(k*q))
    obtain ⟨r, hr, hor, hB, hlo, hhi⟩ := prime_multiple_in_interval (Nat.mul_pos hk hp.pos) hu
    exact ⟨r, hr, hor, hB, h (k*q*r) hlo hhi (dvd_mul_of_dvd_left (dvd_mul_left q k) r)⟩

/-- Each k occurs times an arbitrarily large cofactor coprime to k. The cofactor
    is a large odd prime, possibly times one fixed odd prime independent of k. -/
theorem coprime_prime_multipliers :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ∀ k B : ℕ, 0 < k →
      ∃ r : ℕ, r.Prime ∧ Odd r ∧ B < r ∧
        let c := if q ∣ k then r else q*r
        c.Coprime k ∧ ∃ i, 1 ≤ i ∧ a i = k*c := by
  obtain ⟨q, hp, ho, h⟩ := uniform_prime_multiplier
  refine ⟨q, hp, ho, ?_⟩
  intro k B hk
  have cop {r : ℕ} (hr : r.Prime) (hlt : k < r) : r.Coprime k :=
    hr.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hk hd))
  by_cases hd : q ∣ k
  · obtain ⟨m, hm⟩ := hd
    have hmpos : 0 < m := by
      by_contra! hz
      simp [show m = 0 by omega] at hm
      omega
    obtain ⟨r, hr, hor, hB, i, hi, ha⟩ := h m (max B k) hmpos
    refine ⟨r, hr, hor, by omega, ?_⟩
    simp only [if_pos (show q ∣ k from ⟨m, hm⟩)]
    exact ⟨cop hr (by omega), i, hi, by simpa only [hm, Nat.mul_comm m q] using ha⟩
  · obtain ⟨r, hr, hor, hB, i, hi, ha⟩ := h k (max B k) hk
    refine ⟨r, hr, hor, by omega, ?_⟩
    simp only [if_neg hd]
    exact ⟨(hp.coprime_iff_not_dvd.mpr hd).mul_left (cop hr (by omega)),
      i, hi, by simpa only [Nat.mul_assoc] using ha⟩

private theorem coprime_start_for_prime {q k M : ℕ} (hq : q.Prime) (hlarge : 5 < q)
    (hk : ¬ q ∣ k) (hM : 0 < M) :
    ∃ c : ℕ, 0 < c ∧ Odd c ∧ c.Coprime M ∧ q ∣ k*c+6 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hk' : (k : ZMod q) ≠ 0 := fun h => hk ((ZMod.natCast_eq_zero_iff k q).mp h)
  have h6 : (6 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 6 q).mp h
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    have hne : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
    omega
  let a : ZMod q := -(6 / (k : ZMod q))
  have ha : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero h6 hk')
  have hac : a.val.Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact ha (by simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h)
  obtain ⟨c, hbig, hc, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (M+2) hq.ne_zero hac
  have hcast : (c : ZMod q) = a := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  refine ⟨c, hc.pos, hc.odd_of_ne_two (by omega), hc.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hM h).not_gt (by omega)), ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hcast]
  dsimp [a]
  field_simp
  ring

private theorem coprime_shift_in_interval {k q M c B : ℕ}
    (hk : 0 < k) (hq : 0 < q) (hM : 0 < M) (hc : Odd c)
    (hcop : c.Coprime M) (hd : q ∣ k*c+6) :
    ∃ C : ℕ, ∀ u > C, ∃ t : ℕ, B < t ∧ Odd t ∧ t.Coprime M ∧
      q ∣ k*t+6 ∧ u ≤ k*t+6 ∧ k*t+6 ≤ 3*u := by
  let P := 2*q*M
  let s := k*P
  have hs : 0 < s := Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos (by decide) hq) hM)
  refine ⟨k*c+6+s+k*B+6, ?_⟩
  intro u hu
  let h := u/s+1
  let t := c+P*h
  have hvalue : k*t+6 = k*c+6+s*(u/s)+s := by
    dsimp only [t, h, s]
    ring
  have hdiv := Nat.mod_add_div u s
  have hrem := Nat.mod_lt u hs
  have hlo : u ≤ k*t+6 := by omega
  have hhi : k*t+6 ≤ 3*u := by omega
  have hB : B < t := by
    by_contra! hle
    have := Nat.mul_le_mul_left k hle
    omega
  refine ⟨t, hB, ?_, ?_, ?_, hlo, hhi⟩
  · obtain ⟨a, ha⟩ := hc
    refine ⟨a+q*M*h, ?_⟩
    dsimp only [t, P]
    rw [ha]
    ring
  · have ht : t = c+M*(2*q*h) := by dsimp only [t, P]; ring
    rw [ht]
    exact (Nat.coprime_add_mul_left_left c M _).mpr hcop
  · have ht : k*t+6 = (k*c+6)+q*(2*k*M*h) := by dsimp only [t, P]; ring
    rw [ht]
    exact dvd_add hd (dvd_mul_right q _)

/-- For any odd multiple k of fifteen, its occurring odd multiples can have
    arbitrarily large cofactors coprime to any prescribed positive integer. -/
theorem coprime_cofactors_of_fifteen {k : ℕ} (hk : Odd k) (h15 : 15 ∣ k)
    (M B : ℕ) (hM : 0 < M) :
    ∃ t : ℕ, B < t ∧ Odd t ∧ t.Coprime M ∧ ∃ i, 1 ≤ i ∧ a i = k*t := by
  have hkpos : 0 < k := by obtain ⟨s, hs⟩ := hk; omega
  have cop {r : ℕ} (hp : r.Prime) (hr : M < r) : r.Coprime M :=
    hp.coprime_iff_not_dvd.mpr (fun hd => hr.not_ge (Nat.le_of_dvd hM hd))
  rcases prime_dilates_or_prime_intervals with hdil | ⟨q, hp, ho, grid⟩
  · obtain ⟨r, hpr, hor, hr, h⟩ := hdil (max k (max M B))
    exact ⟨r, by omega, hor, cop hpr (by omega), h k hkpos (by omega)⟩
  · by_cases hd : q ∣ k
    · obtain ⟨u, hu, hgrid⟩ := grid ((max M B + 3)*k)
      obtain ⟨r, hpr, hor, hr, hlo, hhi⟩ := prime_multiple_in_interval hkpos hu
      exact ⟨r, by omega, hor, cop hpr (by omega),
        hgrid _ hlo hhi (dvd_mul_of_dvd_left hd r)⟩
    · have hk3 : 3 ∣ k := (show 3 ∣ 15 by decide).trans h15
      have hk5 : 5 ∣ k := (show 5 ∣ 15 by decide).trans h15
      have hq : 5 < q := by
        have h3 : q ≠ 3 := fun h => hd (h ▸ hk3)
        have h5 : q ≠ 5 := fun h => hd (h ▸ hk5)
        obtain ⟨v, hv⟩ := ho
        have := hp.two_le
        omega
      obtain ⟨c, _, hoc, hcop, hqc⟩ := coprime_start_for_prime hp hq hd hM
      obtain ⟨C, hC⟩ := coprime_shift_in_interval (B := B) hkpos hp.pos hM hoc hcop hqc
      obtain ⟨u, hu, hgrid⟩ := grid C
      obtain ⟨t, ht, hot, htc, hqt, hlo, hhi⟩ := hC u hu
      refine ⟨t, ht, hot, htc, ?_⟩
      obtain ⟨n, hn⟩ := index_of_occurrence (by omega : 1 < k*t+6) (hgrid _ hlo hhi hqt)
      have hkt : ∃ w, k*t = 6*w+3 := by
        obtain ⟨s, hs⟩ := dvd_mul_of_dvd_left hk3 t
        obtain ⟨v, hv⟩ := hk.mul hot
        exact ⟨s/2, by omega⟩
      obtain ⟨w, hw⟩ := hkt
      rw [hw]
      exact five_dvd_triple_pred_occurs (n := n) (by omega) (hw ▸ dvd_mul_of_dvd_left hk5 t)

/-- For every prescribed odd k, arbitrarily large odd multiples of k occur. -/
theorem odd_multiples_unbounded (k B : ℕ) (hk : Odd k) :
    ∃ n, 1 ≤ n ∧ B < a n ∧ Odd (a n) ∧ k ∣ a n := by
  obtain ⟨q, hp, ho, h⟩ := uniform_prime_multiplier
  have hkpos : 0 < k := by obtain ⟨v, hv⟩ := hk; omega
  obtain ⟨r, _, hor, hB, n, hn, ha⟩ := h k B hkpos
  have hle : r ≤ k*q*r := by
    have hpos : 1 ≤ k*q := Nat.mul_pos hkpos hp.pos
    simpa only [one_mul] using Nat.mul_le_mul_right r hpos
  refine ⟨n, hn, ha ▸ hB.trans_le hle, ha ▸ (hk.mul ho).mul hor, ?_⟩
  rw [ha, Nat.mul_assoc]
  exact dvd_mul_right _ _

/-- If a multiple descends to an odd prime, an even term reaches the stated
bound within two further steps. -/
theorem even_after_prime_from_multiple {n m p : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 2 ≤ m)
    (hx : (terms n).getLastD 0 = m*p) (hn : next (terms n) = p) :
    ∃ E ∈ terms (n+3), Even E ∧ (m+1)*(p-1) ≤ E := by
  let y := next (terms (n+1))
  have hypos : 2 ≤ y := (next_fresh (history_wellformed (n+1)).1).1
  have hpLast : (terms (n+1)).getLastD 0 = p := by
    simpa only [terms, List.getLastD_concat] using hn
  have hyLast : (terms (n+2)).getLastD 0 = y := by simp only [terms, List.getLastD_concat, y]
  have hgc : 1 < y.gcd p := by
    rw [← hpLast]
    exact (powpred_direction (L := terms (n+1)) (x := y) rfl (by omega)).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  obtain ⟨j, hj⟩ := prime_divides_of_gcd hp hgc
  have hyj : y = j*p := hj.trans (Nat.mul_comm _ _)
  have hxy : m*p < y := hx ▸ (prime_exit_above_entry hp hn).1
  have hmj : m+1 ≤ j := by
    by_contra! h
    exact hxy.not_ge (hyj ▸ Nat.mul_le_mul_right p (by omega))
  have hbound : (m+1)*(p-1) ≤ y-j := by
    have hb := Nat.mul_le_mul_right (p-1) hmj
    simpa only [Nat.mul_sub, Nat.mul_one, ← hyj] using hb
  rcases Nat.even_or_odd y with hey | hoy
  · exact ⟨y, mem_history_mono (Nat.le_succ (n+2)) (hyLast ▸ last_mem_history (n+2)),
      hey, hbound.trans (Nat.sub_le _ _)⟩
  · let d := y.minFac
    have hdpos : 0 < d := Nat.minFac_pos _
    have hd : d ∣ y := Nat.minFac_dvd _
    have hdprime : d.Prime := Nat.minFac_prime (by omega : y ≠ 1)
    have hdj : d ≤ j := Nat.minFac_le_of_dvd (by omega : 1 < j) (hyj ▸ dvd_mul_right j p)
    have hjy : j < y := by
      obtain ⟨a, ha⟩ := ho
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have h := Nat.mul_le_mul_left j hp3
      omega
    have hbe : (m+1)*(p-1) ≤ y-d := hbound.trans (by omega)
    have he : Even (y-d) := by
      obtain ⟨b, hb⟩ := hoy.of_dvd_nat hd
      obtain ⟨a, ha⟩ := hoy
      exact ⟨a-b, by omega⟩
    refine ⟨y-d, ?_, he, hbe⟩
    by_cases hseen : y-d ∈ terms (n+2)
    · exact mem_history_mono (Nat.le_succ (n+2)) hseen
    · have hcan : y-d ∈ below (terms (n+2)) := by
        simp only [below, Finset.mem_filter, Finset.mem_range, hyLast]
        exact ⟨by omega, by omega, hseen,
          hdprime.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
            (Nat.dvd_gcd (Nat.dvd_sub hd (dvd_refl d)) hd))⟩
      have hnext : next (terms (n+2)) = y-d := by
        rw [next, if_pos ⟨_, hcan⟩]
        apply le_antisymm _ (Finset.le_sup (f := id) hcan)
        apply Finset.sup_le
        intro z hz
        simp only [below, Finset.mem_filter, Finset.mem_range, hyLast] at hz
        have hg := Nat.gcd_dvd_right z y
        have hmin : d ≤ z.gcd y := Nat.minFac_le_of_dvd hz.2.2.2 hg
        have := Nat.le_of_dvd (by omega : 0 < y-z) (Nat.dvd_sub hg (Nat.gcd_dvd_left z y))
        change z ≤ y-d
        omega
      exact List.mem_append.mpr (.inr (List.mem_singleton.mpr hnext.symm))

private theorem two_even_entries_below_frontier (S : Finset ℕ) (b : ℕ)
    (hs : ∀ i ∈ S, Even ((terms i).getLastD 0) ∧ (terms i).getLastD 0 ≤ b ∧
      Odd (next (terms i)) ∧ ∃ E ∈ terms (i+3), Even E ∧ b ≤ E) :
    S.card ≤ 2 := by
  by_contra! hlarge
  let f := S.orderEmbOfFin rfl
  let i := f ⟨0, by omega⟩
  let j := f ⟨1, by omega⟩
  let k := f ⟨2, by omega⟩
  have hij : i < j := f.strictMono (show (⟨0, by omega⟩ : Fin S.card) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have hjk : j < k := f.strictMono (show (⟨1, by omega⟩ : Fin S.card) < ⟨2, by omega⟩ from Nat.one_lt_two)
  obtain ⟨_, _, hoi, E, hE, he, hb⟩ := hs i (S.orderEmbOfFin_mem rfl _)
  obtain ⟨hej, _, hoj, _⟩ := hs j (S.orderEmbOfFin_mem rfl _)
  obtain ⟨hek, hkb, _, _⟩ := hs k (S.orderEmbOfFin_mem rfl _)
  have sep {s t : ℕ} (hst : s < t) (ho : Odd (next (terms s)))
      (he : Even ((terms t).getLastD 0)) : s+2 ≤ t := by
    by_contra! h
    have ht : t = s+1 := by omega
    exact (Nat.not_even_iff_odd.mpr ho) (by simpa only [ht, terms, List.getLastD_concat] using he)
  have h1 := sep hij hoi hej
  have h2 := sep hjk hoj hek
  have hodd : Odd ((terms (j+1)).getLastD 0) := by simpa only [terms, List.getLastD_concat] using hoj
  have hval := (history_wellformed k).1
  have hseen := even_prefix_at_odd hodd (mem_history_mono (show i+3 ≤ j+1 by omega) hE)
    he hek (by omega) (hkb.trans hb)
  rcases mem_history_index hseen with h | ⟨s, hsj, hsk⟩
  · omega
  · have := last_injective hsk
    omega

/-- In a shell of large primes, only a bounded number can enter from an even
    parent with bounded coefficient. The bound is independent of the shell's size. -/
theorem bounded_even_prime_entries {L t : ℕ} (ht : L+2 ≤ t) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ 2*t ≤ p ∧ p ≤ 4*t ∧
      ∃ n m : ℕ, 2 ≤ m ∧ m ≤ L ∧ Even ((terms n).getLastD 0) ∧
        (terms n).getLastD 0 = m*p ∧ next (terms n) = p) :
    S.card ≤ (4*L+1)*2 := by
  classical
  have picks (p : ℕ) (h : p ∈ S) := (hS p h).2.2.2.2
  choose! n m h2 hL he hx hn using picks
  let src (i : ℕ) := (terms i).getLastD 0
  let I := S.image n
  have hinj : Set.InjOn n (↑S : Set ℕ) := by
    intro a ha b hb hab
    exact (hn a ha).symm.trans ((congrArg (fun i => next (terms i)) hab).trans (hn b hb))
  have hcard : I.card = S.card := Finset.card_image_of_injOn hinj
  have ht0 : 0 < t := by omega
  let band (i : ℕ) := src i / t
  have bounds (p : ℕ) (hpS : p ∈ S) : src (n p) ≤ 4*L*t := by
    change (terms (n p)).getLastD 0 ≤ _
    rw [hx p hpS]
    calc m p*p ≤ L*(4*t) := Nat.mul_le_mul (hL p hpS) (hS p hpS).2.2.2.1
         _ = 4*L*t := by ring
  have hband : ∀ i ∈ I, band i ∈ Finset.range (4*L+1) := by
    rintro _ hi
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul ht0).mpr
    rw [Nat.add_mul, one_mul]
    have := bounds p hpS
    omega
  by_contra! hmany
  obtain ⟨v, _, hcount⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hband
    (by simpa only [Finset.card_range, hcard] using hmany : (Finset.range (4*L+1)).card*2 < I.card)
  have hfew := two_even_entries_below_frontier (I.filter fun i => band i = v) ((v+1)*t) (by
    intro i hi
    obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hp, ho, hlo, _, _⟩ := hS p hpS
    obtain ⟨E, hseen, heven, hE⟩ := even_after_prime_from_multiple hp ho (h2 p hpS) (hx p hpS) (hn p hpS)
    have hu : src (n p) < (v+1)*t := (Nat.div_lt_iff_lt_mul ht0).mp (by change band (n p) < v+1; omega)
    refine ⟨he p hpS, hu.le, by rw [hn p hpS]; exact ho, E, hseen, heven, ?_⟩
    have hb : v*t ≤ src (n p) := (Nat.le_div_iff_mul_le ht0).mp hv.ge
    have hs : src (n p) = m p*p := hx p hpS
    have hm := hL p hpS
    rw [Nat.mul_sub, Nat.add_mul, one_mul, Nat.mul_one] at hE
    rw [Nat.add_mul, one_mul]
    omega)
  omega

/-- In every prime interval [2t,4t], apart from at most eighteen exceptions, the
    first multiple of p is traversed as 2p+2, 2p, 2p-2. The bound is independent of t. -/
theorem first_double_bypasses_in_prime_intervals (t : ℕ) (ht : 4 ≤ t) :
    ∃ E : Finset ℕ, E.card ≤ 18 ∧ ∀ p ∈ Finset.Icc (2*t) (4*t), p.Prime → p ∉ E →
      ∃ i, 3 ≤ i ∧ i ≤ max 36 (3*p) ∧
        (∀ j, 1 ≤ j → j < i → ¬p ∣ a j) ∧
        a (i-1) = 2*p+2 ∧ a i = 2*p ∧ a (i+1) = 2*p-2 := by
  classical
  let E := (Finset.Icc (2*t) (4*t)).filter fun p =>
    p.Prime ∧ ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p
  have hcard : E.card ≤ (4*2+1)*2 := by
    apply bounded_even_prime_entries (L := 2) (t := t) ht
    intro p hpE
    obtain ⟨hi, hp, n, hx, hn⟩ := Finset.mem_filter.mp hpE
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact ⟨hp, hp.odd_of_ne_two (by omega), hlo, hhi, n, 2, le_rfl, le_rfl,
      hx ▸ (show Even (2*p) from ⟨p, by omega⟩), hx, hn⟩
  refine ⟨E, hcard, ?_⟩
  intro p hI hp hgood
  have hlo := (Finset.mem_Icc.mp hI).1
  obtain ⟨i, hi, htime, hd, hfirst, _, hmove⟩ := first_prime_multiple_itinerary hp
    (hp.odd_of_ne_two (by omega))
  refine ⟨i, hi, htime, hfirst, ?_⟩
  rcases hmove with ⟨hprime, _⟩ | ⟨hprev, hnext⟩
  · have hpos : i-2+2 = i := by omega
    have hsrc : (terms (i-2)).getLastD 0 = 2*p := (a_add_two_eq_last _).symm.trans (hpos ▸ hd)
    have hdnext : next (terms (i-2)) = p := by
      have he := a_add_two_eq_last (i-2+1)
      simp only [terms, List.getLastD_concat] at he
      rw [show i-2+1+2 = i+1 by omega, hprime] at he
      exact he.symm
    exact (hgood (Finset.mem_filter.mpr ⟨hI, hp, i-2, hsrc, hdnext⟩)).elim
  · exact ⟨hprev, hd, hnext⟩

private theorem small_parent_of_no_dilates {L p : ℕ} (hp : p.Prime) (ho : Odd p) (hl : L < p)
    (hocc : ∃ t, 1 ≤ t ∧ a t = p)
    (hL : ¬∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) :
    ∃ n m : ℕ, 2 ≤ m ∧ m ≤ L ∧ (terms n).getLastD 0 = m*p ∧ next (terms n) = p := by
  obtain ⟨i, hi⟩ := index_of_occurrence hp.one_lt hocc
  cases i with
  | zero =>
    change 2 = p at hi
    exact ((by decide : ¬Odd (2 : ℕ)) (hi ▸ ho)).elim
  | succ n =>
    have hn : next (terms n) = p := by simpa only [terms, List.getLastD_concat] using hi
    obtain ⟨hr, _, _, hg⟩ := Finset.mem_filter.mp (below_of_next_prime hp (history_wellformed n).1 hn)
    have hlt := Finset.mem_range.mp hr
    obtain ⟨m, hm⟩ := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm] using hg)
    have hm' := hm.trans (Nat.mul_comm p m)
    have h2 : 2 ≤ m := by
      by_contra! h
      have := Nat.mul_le_mul_right p (show m ≤ 1 by omega)
      simp only [one_mul] at this
      omega
    refine ⟨n, m, h2, ?_, hm', hn⟩
    by_contra! hbig
    apply hL ⟨p, hp, ho, hl, ?_⟩
    intro j hj hjL
    apply (prime_exit_above_entry hp hn).2 j hj
    have := Nat.mul_le_mul_right p (hjL.trans hbig.le)
    omega

open Classical in
/-- Unless the prime grids are arbitrarily long, every sufficiently high missing
    multiple of one fixed odd D imposes a uniform bound on the number of prime
    terms in the indicated interval below it. -/
theorem sparse_prime_terms_at_missing_multiples :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    ∃ D C B : ℕ, Odd D ∧ ∀ t z : ℕ, B ≤ t → 4*t ≤ z → z ≤ 6*t → D ∣ z →
      (¬∃ i, 1 ≤ i ∧ a i = z) →
      ((Finset.Icc (2*t) (4*t)).filter (fun p => p ∈ occurringPrimes)).card ≤ C := by
  classical
  by_cases h : ∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r
  · exact .inl h
  right
  obtain ⟨L, hL⟩ := Classical.not_forall.mp h
  let D := ∏ j ∈ Finset.range (L+1), (2*j+1)
  have hD : Odd D := Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb)
    (by decide) (fun j _ => ⟨j, by omega⟩)
  refine ⟨D, (4*L+1)*2, L+2, hD, ?_⟩
  intro t z ht hlo hhi hDz hmiss
  apply bounded_even_prime_entries ht
  intro p hmem
  obtain ⟨hI, hp, hocc⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hloP, hhiP⟩ := Finset.mem_Icc.mp hI
  have hop := hp.odd_of_ne_two (by omega)
  obtain ⟨n, m, hm, hmL, hx, hn⟩ := small_parent_of_no_dilates hp hop (by omega) hocc hL
  refine ⟨hp, hop, hloP, hhiP, n, m, hm, hmL, ?_, hx, hn⟩
  by_contra he
  have hom : Odd m := (hx ▸ (Nat.not_even_iff_odd.mp he)).of_dvd_nat (dvd_mul_right m p)
  obtain ⟨j, hj⟩ := hom
  have hmD : m ∣ D := by
    rw [hj]
    exact Finset.dvd_prod_of_mem (fun j : ℕ => 2*j+1) (Finset.mem_range.mpr (by omega : j < L+1))
  have hpos : 0 < z := by omega
  have hgc := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (m*p) hpos)
    (Nat.dvd_gcd (hmD.trans hDz) (dvd_mul_right m p))
  apply hmiss (occurs_of_downward_step n z hpos (hx ▸ (by omega : 1 < z.gcd (m*p))) (hn ▸ (by omega)) ?_)
  rw [hx]
  have hmp := Nat.mul_le_mul_right p (show 3 ≤ m by omega)
  omega

section

open Finset Filter

private theorem centralBinom_interval_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt) * 4^(2*n/3) *
      (2*n)^(((Ioc n (2*n)).filter Nat.Prime).card) := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let H := (Ioc n (2*n)).filter Nat.Prime
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hbase : 1 ≤ 2*n := by omega
  have hsub : S ∪ H ⊆ range (2*n+1) := by
    intro p hp
    rcases mem_union.mp hp with hs | hh
    · have := mem_range.mp (mem_filter.mp hs).1
      exact mem_range.mpr (by omega)
    · have := (mem_Ioc.mp (mem_filter.mp hh).1).2
      exact mem_range.mpr (by omega)
  have hdis : Disjoint S H := Finset.disjoint_left.mpr fun p hs hh => by
    have := mem_range.mp (mem_filter.mp hs).1
    have := (mem_Ioc.mp (mem_filter.mp hh).1).1
    omega
  have heq : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ H, f p := by
    rw [← prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset hsub
    intro p hp hout
    dsimp only [f]
    by_cases hprime : p.Prime
    · have hp2 := mem_range.mp hp
      have hpn : p ≤ n := by
        by_contra! hgt
        exact hout (mem_union_right S (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, by omega⟩, hprime⟩))
      have hp3 : 2*n/3 < p := by
        by_contra! hle
        exact hout (mem_union_left H (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  rw [heq]
  apply Nat.mul_le_mul
  · rw [← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*n from
        Nat.pow_factorization_choose_le (by omega))).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ hbase
      have hin : S.filter (· ≤ Nat.sqrt (2*n)) ⊆ Icc 1 (Nat.sqrt (2*n)) := by
        intro p h
        obtain ⟨hs, hp⟩ := mem_filter.mp h
        exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, hp⟩
      simpa using card_le_card hin
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' fun p hp => (show f p ≤ p from ?_)).trans ?_
      · obtain ⟨hs, hlarge⟩ := mem_filter.mp hp
        exact (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le
          (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hlarge)))).trans (pow_one p).le
      · exact Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
          (mem_filter.mp hp).2.one_lt.le
  · simpa [H] using Finset.prod_le_prod' (s := H) (g := fun _ : ℕ => 2*n)
      (fun p _ => (show f p ≤ 2*n from Nat.pow_factorization_choose_le (by omega)))

private theorem eventually_many_primes_in_double_interval (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C ≤ ((Ioc n (2*n)).filter Nat.Prime).card := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).bound
    (show 0 < Real.log 4/12 by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge X
  filter_upwards [Filter.eventually_ge_atTop (max N (max 4 ((C+1)^2)))] with n hn
  have hn4 : 4 ≤ n := by omega
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn4
  have hXn : X ≤ (2:ℝ)*n := hN.trans (by exact_mod_cast (show N ≤ 2*n by omega))
  have hs := hX _ hXn
  have hlog : Real.log (2*n) ≤ Real.log 4/12 * Real.sqrt (2*n) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (2:ℝ)*n)),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] using hs
  have hsC : (C:ℝ)+1 ≤ Real.sqrt (2*n) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show (C+1)^2 ≤ 2*n by omega)
  have hsN : ((2*n).sqrt : ℝ) ≤ Real.sqrt (2*n) := by
    simpa using Real.nat_sqrt_le_real_sqrt (a := 2*n)
  have hlog0 : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have hsquare : (Real.sqrt (2*n))^2 = 2*n := Real.sq_sqrt (by positivity)
  have hpow : (((2*n).sqrt:ℝ)+C+1)*Real.log (2*n) ≤ (n:ℝ)*Real.log 4/3 := by
    calc
      _ ≤ (2*Real.sqrt (2*n))*Real.log (2*n) := mul_le_mul_of_nonneg_right (by linarith) hlog0
      _ ≤ (2*Real.sqrt (2*n))*(Real.log 4/12*Real.sqrt (2*n)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by linear_combination Real.log 4/6 * hsquare
  by_contra! hcard
  have hbin := centralBinom_interval_bound n (by omega)
  have hbl := Nat.four_pow_lt_mul_centralBinom n hn4
  have hcalc : 4^n < (2*n)^((2*n).sqrt+C+1) * 4^(2*n/3) := by
    calc
      4^n < n*n.centralBinom := hbl
      _ ≤ (2*n) * ((2*n)^((2*n).sqrt) * 4^(2*n/3) * (2*n)^C) := by
        apply Nat.mul_le_mul (by omega)
        exact hbin.trans (Nat.mul_le_mul_left _ (pow_right_mono₀ (by omega) hcard.le))
      _ = _ := by rw [pow_add, pow_add]; ring
  have hrr : (4:ℝ)^n < (2*(n:ℝ))^((2*n).sqrt+C+1) * 4^(2*n/3) := by exact_mod_cast hcalc
  have hlogs := Real.log_lt_log (by positivity) hrr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlogs
  push_cast at hlogs
  have hdiv : ((2*n/3 : ℕ) : ℝ) ≤ 2*(n:ℝ)/3 := by
    simpa using (Nat.cast_div_le (α := ℝ) : (↑(2*n/3 : ℕ) : ℝ) ≤ ↑(2*n : ℕ) / ↑(3:ℕ))
  linarith [mul_le_mul_of_nonneg_right hdiv hlog4.le]
end

/-- If every sufficiently large prime appears, either arbitrarily large primes
provide long initial grids, or all positive multiples of one odd number appear. -/
theorem prime_dilates_or_full_odd_multiples_of_prime_coverage {P : ℕ}
    (hpr : ∀ p > P, p.Prime → ∃ i, 1 ≤ i ∧ a i = p) :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ t, 1 ≤ t ∧ a t = j*r) ∨
    ∃ D : ℕ, Odd D ∧ ∀ z : ℕ, 0 < z → D ∣ z → ∃ i, 1 ≤ i ∧ a i = z := by
  classical
  rcases sparse_prime_terms_at_missing_multiples with hgrid | ⟨D, C, B, hD, hs⟩
  · exact .inl hgrid
  right
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_many_primes_in_double_interval (C+1))
  let S := B+N+P+5
  let u := 8*S+1
  have hDpos : 0 < D := by obtain ⟨j, hj⟩ := hD; omega
  refine ⟨D*u, hD.mul (show Odd u from ⟨4*S, by dsimp [u]; omega⟩), ?_⟩
  intro z hz hdiv
  have hlower : u ≤ z := (Nat.le_mul_of_pos_left u hDpos).trans (Nat.le_of_dvd hz hdiv)
  let t := z/4
  have ht : S ≤ t := by dsimp [u] at hlower; dsimp [t]; omega
  have hB : B ≤ t := by dsimp [S] at ht; omega
  have hP : P ≤ 2*t := by dsimp [S] at ht; omega
  have hN' : N ≤ 2*t := by dsimp [S] at ht; omega
  have h2 : 2 ≤ t := by dsimp [S] at ht; omega
  by_contra hmiss
  have hsmall := hs t z hB (by dsimp [t]; omega) (by dsimp [t] at h2 ⊢; omega)
    ((dvd_mul_right D u).trans hdiv) hmiss
  have hsub : ((Finset.Ioc (2*t) (2*(2*t))).filter Nat.Prime) ⊆
      ((Finset.Icc (2*t) (4*t)).filter (fun p => p ∈ occurringPrimes)) := by
    intro p hp
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.le, by omega⟩,
      ⟨hp, hpr p (hP.trans_lt hlo) hp⟩⟩
  have hbig := (hN (2*t) hN').trans (Finset.card_le_card hsub)
  omega

/-- An occurring odd prime whose quintuple is absent either came from its double
    or lies in a triple-to-quadruple passage covering every intervening multiple of three. -/
theorem triple_entry_of_missing_quintuple {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hocc : ∃ i, 1 ≤ i ∧ a i = p) (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = 5*p)
    (hpair : ¬ ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p) :
    ∃ n, (terms n).getLastD 0 = 3*p ∧ next (terms n) = p ∧ next (terms (n+1)) = 4*p ∧
      ∀ z, p ≤ z → z ≤ 3*p → 3 ∣ z → ∃ i, 1 ≤ i ∧ a i = z := by
  obtain ⟨i, hi⟩ := index_of_occurrence hp.one_lt hocc
  cases i with
  | zero => change 2 = p at hi; omega
  | succ n =>
    have hn : next (terms n) = p := by simpa only [terms, List.getLastD_concat] using hi
    let x := (terms n).getLastD 0
    let y := next (terms (n+1))
    obtain ⟨hxy, hcover⟩ := prime_exit_above_entry hp hn
    change x < y at hxy
    have hx4 : x < 4*p := by
      by_contra! h
      exact hmiss (hcover 5 (by decide) (show 5*p ≤ x+p by omega))
    have hcan := Finset.mem_filter.mp (below_of_next_prime hp (history_wellformed n).1 hn)
    have hpx : p < x := Finset.mem_range.mp hcan.1
    have hgx : 1 < x.gcd p := by simpa only [Nat.gcd_comm] using hcan.2.2.2
    obtain ⟨j, hj⟩ := prime_divides_of_gcd hp hgx
    have hxj : x = j*p := hj.trans (Nat.mul_comm _ _)
    have hj4 : j < 4 := by
      by_contra! h
      exact hx4.not_ge (hxj ▸ Nat.mul_le_mul_right p h)
    have hj1 : 1 < j := by
      by_contra! h
      have hb := Nat.mul_le_mul_right p h
      rw [one_mul, ← hxj] at hb
      omega
    have hj2 : j ≠ 2 := fun h => hpair ⟨n, h ▸ hxj, hn⟩
    have hx : x = 3*p := (show j = 3 by omega) ▸ hxj
    have hy5 : y < 5*p := by
      by_contra! h
      apply hmiss (occurs_of_upward_step (n+1) (5*p) (by omega) ?_ ?_ h)
      · rw [hi, Nat.gcd_eq_right (dvd_mul_left p 5)]
        exact hp.one_lt
      · change (terms (n+1)).getLastD 0 < y
        rw [hi]
        omega
    have hgy : 1 < y.gcd p := by
      rw [← hi]
      exact (powpred_direction (L := terms (n+1)) (x := y) rfl (by omega)).elim
        (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
    obtain ⟨k, hk⟩ := prime_divides_of_gcd hp hgy
    have hyk : y = k*p := hk.trans (Nat.mul_comm _ _)
    have hk5 : k < 5 := by
      by_contra! h
      exact hy5.not_ge (hyk ▸ Nat.mul_le_mul_right p h)
    have hk3 : 3 < k := by
      by_contra! h
      have hb := Nat.mul_le_mul_right p h
      omega
    refine ⟨n, hx, hn, (show k = 4 by omega) ▸ hyk, ?_⟩
    intro z hlo hhi hd
    apply occurs_of_downward_step n z (by omega) ?_ (hn ▸ hlo) (show z ≤ x from hx ▸ hhi)
    change 1 < z.gcd x
    exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd (hx ▸ dvd_mul_right 3 p)))

/-- If all sufficiently large primes occur, then either arbitrarily large
primes occur together with their quintuples or every sufficiently large
multiple of three occurs. -/
theorem prime_quintuples_or_all_large_triples
    (hprime : ∃ Q : ℕ, ∀ p ≥ Q, p.Prime → ∃ t, 1 ≤ t ∧ a t = p) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p) ∨
    ∃ K : ℕ, ∀ k ≥ K, 3 ∣ k → ∃ t, 1 ≤ t ∧ a t = k := by
  classical
  by_cases h : ∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p
  · exact .inl h
  right
  obtain ⟨B, hB⟩ := not_forall.mp h
  obtain ⟨Q, hQ⟩ := hprime
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_many_primes_in_double_interval 19)
  refine ⟨4*(N+Q+B+5), ?_⟩
  intro k hk hthree
  let t := k/4
  have ht : N+Q+B+5 ≤ t := by dsimp only [t]; omega
  have hband : 4*t ≤ k ∧ k ≤ 6*t := by dsimp only [t]; omega
  let S := (Finset.Ioc (2*t) (4*t)).filter Nat.Prime
  have hmany : 19 ≤ S.card := by
    simpa only [S, show 2*(2*t) = 4*t by omega] using hN (2*t) (by omega)
  by_contra hkmiss
  have hsmall : S.card ≤ 18 := by
    apply bounded_even_prime_entries (L := 2) (t := t) (by omega)
    intro p hpS
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
    have hocc := hQ p (by omega) hp
    have h5 : ¬ ∃ i, 1 ≤ i ∧ a i = 5*p := fun hf => hB ⟨p, by omega, hp, hocc, hf⟩
    by_cases hpair : ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p
    · obtain ⟨n, hx, hn⟩ := hpair
      exact ⟨hp, hp.odd_of_ne_two (by omega), hlo.le, hhi, n, 2, le_rfl, le_rfl,
        hx ▸ (show Even (2*p) from ⟨p, by omega⟩), hx, hn⟩
    · obtain ⟨_, _, _, _, cover⟩ := triple_entry_of_missing_quintuple hp (by omega) hocc h5 hpair
      exact (hkmiss (cover k (by omega) (by omega) hthree)).elim
  omega

private theorem bounded_cofactor_record_card_le (S : Finset ℕ) (C K R : ℕ)
    (hsize : ∀ x ∈ S, 0 < x ∧ x ≤ R)
    (hshape : ∀ x ∈ S, (∀ s : ℕ, s.Prime → s ∣ x → s ≤ C) ∨
      ∃ s m : ℕ, s.Prime ∧ 1 ≤ m ∧ m ≤ K ∧ x = m*s) :
    S.card ≤ C.factorial * (R.sqrt + 1) + (K+1) * R.primeCounting := by
  classical
  let smooth := S.filter (fun x => ∀ s : ℕ, s.Prime → s ∣ x → s ≤ C)
  have hs : smooth.card ≤ C.factorial * (R.sqrt + 1) := by
    apply smooth_card_le smooth C (R.sqrt + 1)
    · intro x hx
      obtain ⟨hpos, hle⟩ := hsize x (Finset.mem_filter.mp hx).1
      exact ⟨hpos, hle.trans (Nat.lt_succ_sqrt' R).le⟩
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
  let pairs := Finset.range (K+1) ×ˢ R.primesLE
  let vals := pairs.image (fun z : ℕ × ℕ => z.1*z.2)
  have hvals : vals.card ≤ (K+1) * R.primeCounting := by
    calc
      vals.card ≤ pairs.card := Finset.card_image_le
      _ = (K+1) * R.primeCounting := by simp [pairs, Nat.primesLE_card_eq_primeCounting]
  have hsub : S ⊆ smooth ∪ vals := by
    intro x hx
    rcases hshape x hx with h | ⟨s, m, hp, hm, hmK, heq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · apply Finset.mem_union_right
      have hsr := (Nat.le_mul_of_pos_left s (by omega : 0 < m)).trans
        (heq ▸ (hsize x hx).2 : m*s ≤ R)
      exact Finset.mem_image.mpr ⟨(m,s), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.mem_primesLE.mpr ⟨hsr,hp⟩⟩, heq.symm⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hs hvals))

open Filter in

private theorem eventually_sqrt_primeCounting_lt (D A B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      A*((D*n).sqrt+1)+B*((D*n).primeCounting+1) < n := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · filter_upwards [eventually_gt_atTop (A+B)] with n hn
    simpa using hn
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  let K : ℝ := Real.log 4+1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (4*(D:ℝ)*((B:ℝ)+1)*K))
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge (max X Y)
  filter_upwards [eventually_ge_atTop (max N (max ((4*D*A)^2) (4*(A+B+1))))] with n hn
  have hnD : n ≤ D*n := Nat.le_mul_of_pos_left n hD
  have hNn : (N:ℝ) ≤ ↑(D*n : ℕ) := by exact_mod_cast (show N ≤ D*n by omega)
  have hπ := hX _ ((le_max_left X Y).trans (hN.trans hNn))
  have hl := hY _ ((le_max_right X Y).trans (hN.trans hNn))
  simp only [Nat.floor_natCast] at hπ
  push_cast at hπ hl
  change ((D*n).primeCounting:ℝ) ≤ K*((D:ℝ)*n)/Real.log ((D:ℝ)*n) at hπ
  have hlogpos : 0 < Real.log ((D:ℝ)*n) :=
    lt_of_lt_of_le (by positivity : 0 < 4*(D:ℝ)*((B:ℝ)+1)*K) hl
  have hreal : 4*((B:ℝ)*((D*n).primeCounting:ℝ)) ≤ n := by
    calc
      _ ≤ (4*(B:ℝ))*(K*((D:ℝ)*n)/Real.log ((D:ℝ)*n)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hπ (by positivity)
      _ ≤ n := by
        rw [← mul_div_assoc, div_le_iff₀ hlogpos]
        have hsmall : 4*(D:ℝ)*(B:ℝ)*K ≤ Real.log ((D:ℝ)*n) := by
          apply le_trans _ hl
          gcongr
          linarith
        nlinarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have hcount : 4*(B*(D*n).primeCounting) ≤ n := by exact_mod_cast hreal
  have hlarge : (4*D*A)^2 ≤ D*n := by omega
  have hroot : 4*D*A ≤ (D*n).sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using hlarge)
  have hsize := (Nat.mul_le_mul_right (D*n).sqrt hroot).trans (Nat.sqrt_le (D*n))
  have hs : 4*(A*(D*n).sqrt) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hD
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsize
  simp only [Nat.mul_add, Nat.mul_one]
  omega

private theorem ascending_composite_cofactor {d C i : ℕ} (hdC : d ≤ C)
    (hu : (terms i).getLastD 0 < next (terms i)) (hc : ¬((terms i).getLastD 0).Prime)
    (hshort : ∀ s > C, s.Prime → s ∣ (terms i).getLastD 0 → next (terms i) < (d+1)*s) :
    let x := (terms i).getLastD 0
    x.minFac ≤ C ∧ ((∀ s : ℕ, s.Prime → s ∣ x → s ≤ C) ∨
      ∃ s m : ℕ, s.Prime ∧ 2 ≤ m ∧ m ≤ d ∧ x = m*s) := by
  let x := (terms i).getLastD 0
  have hx : 2 ≤ x := (history_wellformed i).1
  change ¬x.Prime at hc
  change x.minFac ≤ C ∧ _
  by_cases hsmall : ∀ s : ℕ, s.Prime → s ∣ x → s ≤ C
  · exact ⟨hsmall x.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd x), .inl hsmall⟩
  push Not at hsmall
  obtain ⟨s, hs, hsx, hCs⟩ := hsmall
  have hcap := hshort s hCs hs hsx
  obtain ⟨m, hmul⟩ := hsx
  have heq : x = m*s := hmul.trans (Nat.mul_comm _ _)
  have hm2 : 2 ≤ m := by
    have h1 : m ≠ 1 := by
      intro h
      have hxs : x = s := by simpa only [h, one_mul] using heq
      exact hc (hxs ▸ hs)
    have h0 : m ≠ 0 := by intro h; simp [h] at heq; omega
    omega
  have hmd : m ≤ d := by
    by_contra! h
    have hle : (d+1)*s ≤ x := heq ▸ Nat.mul_le_mul_right s h
    exact hcap.not_ge (hle.trans hu.le)
  exact ⟨(Nat.minFac_le_of_dvd (by omega : 1 < m) (heq ▸ dvd_mul_right m s)).trans (hmd.trans hdC),
    .inr ⟨s, m, hs, hm2, hmd, heq⟩⟩

/-- For a fixed d, arbitrarily large primes have all first d+1 positive multiples
    in the sequence, or the primes that occur meet every sufficiently high interval
    (X, (d/2 + 1/(2h))*X], for each fixed positive h. -/
theorem prime_grids_or_bounded_prime_gaps (d : ℕ) (hd : 2 ≤ d) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧
      ∀ j : ℕ, 0 < j → j ≤ d+1 → ∃ i, 1 ≤ i ∧ a i = j*p) ∨
    ∀ h : ℕ, 0 < h → ∃ N : ℕ, ∀ X ≥ N, ∃ p > X, p.Prime ∧
      (∃ i, 1 ≤ i ∧ a i = p) ∧ 2*h*p ≤ (h*d+1)*X := by
  classical
  by_cases hgrids : ∀ B : ℕ, ∃ p > B, p.Prime ∧
    ∀ j : ℕ, 0 < j → j ≤ d+1 → ∃ i, 1 ≤ i ∧ a i = j*p
  · exact .inl hgrids
  right
  obtain ⟨B, hB⟩ := Classical.not_forall.mp hgrids
  let C := max d B
  have short {i : ℕ} (hu : (terms i).getLastD 0 < next (terms i))
      (s : ℕ) (hs : C < s) (hp : s.Prime) (hdv : s ∣ (terms i).getLastD 0) :
      next (terms i) < (d+1)*s := by
    by_contra! hle
    apply hB ⟨s, (le_max_right d B).trans_lt hs, hp, ?_⟩
    intro j hj hjd
    have hpos := Nat.mul_pos hj hp.pos
    apply occurs_of_upward_step i _ hpos _ hu ((Nat.mul_le_mul_right s hjd).trans hle)
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
      (Nat.dvd_gcd (dvd_mul_left s j) hdv))
  intro h hh
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (eventually_sqrt_primeCounting_lt
    (d+1) (h*(C+1)*C.factorial) (h*(C+1)*(d+1)))
  obtain ⟨J, hJ⟩ := last_eventually_gt C
  refine ⟨max 2 (max M (terms J).sum), ?_⟩
  intro X hX
  by_contra hgap
  let R := (d+1)*X
  let H := C.factorial*(R.sqrt+1)+(d+1)*R.primeCounting
  have hbudget : h*(C+1)*H < X := by
    have hb := hM X (by omega)
    change h*(C+1)*C.factorial*(R.sqrt+1) + h*(C+1)*(d+1)*(R.primeCounting+1) < X at hb
    calc h*(C+1)*H = h*(C+1)*C.factorial*(R.sqrt+1)+h*(C+1)*(d+1)*R.primeCounting := by
          dsimp [H]; ring
         _ < X := lt_of_le_of_lt (Nat.add_le_add_left
           (Nat.mul_le_mul_left _ (Nat.le_succ R.primeCounting)) _) hb
  let T (j : ℕ) := d*X+(C+1)*j
  have hbase : X ≤ d*X := Nat.le_mul_of_pos_left X (by omega)
  have crossing (j : ℕ) := first_crossing_minFac (T j) (by dsimp [T]; omega)
  choose i hold hup hceil using crossing
  let src (j : ℕ) := (terms (i j)).getLastD 0
  have hsrc (j : ℕ) : src j ≤ T j := hold j _ (last_mem_history _)
  have hpos (j : ℕ) : 2 ≤ src j := (history_wellformed _).1
  have hspan {j : ℕ} (hj : j ≤ H) : h*((C+1)*j) < X := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hj).trans_lt hbudget
  have hscaled {j : ℕ} (hj : j ≤ H) : h*T j ≤ (h*d+1)*X := by
    calc h*T j = (h*d)*X + h*((C+1)*j) := by dsimp only [T]; ring
         _ ≤ (h*d)*X+X := Nat.add_le_add_left (hspan hj).le _
         _ = (h*d+1)*X := by ring
  have htR {j : ℕ} (hj : j ≤ H) : T j ≤ R := by
    have := (Nat.le_mul_of_pos_left ((C+1)*j) hh).trans_lt (hspan hj)
    calc T j ≤ d*X+X := Nat.add_le_add_left this.le _
         _ = R := by dsimp only [R]; ring
  have composite (j : ℕ) (hj : j ≤ H) : ¬(src j).Prime := by
    intro hp
    have hup' : src j < next (terms (i j)) := (hsrc j).trans_lt (hup j)
    have hJI : J ≤ i j := by
      by_contra! hlt
      have hm : next (terms (i j)) ∈ terms (i j+1) := List.mem_append.mpr (.inr (by simp))
      have hsum := List.le_sum_of_mem (mem_history_mono (show i j+1 ≤ J by omega) hm)
      have ht := hup j
      dsimp [T] at ht
      omega
    have hCs : C < src j := hJ _ hJI
    have hocc := occurs_of_mem (last_mem_history (i j))
    have hy := short hup' (src j) hCs hp (dvd_refl _)
    have hypos := (next_fresh (history_wellformed (i j)).1).1
    have hgc : 1 < (next (terms (i j))).gcd (src j) :=
      (powpred_direction (L := terms (i j)) rfl (by omega)).elim
        (fun hm => (Finset.mem_filter.mp hm).2.2.2) And.right
    obtain ⟨v, hv⟩ := prime_divides_of_gcd hp hgc
    have heq := hv.trans (Nat.mul_comm _ _)
    have hvd : v ≤ d := by
      by_contra! h
      exact hy.not_ge (heq ▸ Nat.mul_le_mul_right _ h)
    have hXlt : X < src j := by
      by_contra! h
      have hle := Nat.mul_le_mul hvd h
      have ht := hup j
      dsimp only [T] at ht
      omega
    have hodd := hp.odd_of_ne_two (by omega)
    have hdouble : 2*src j ∈ terms (i j) := by
      by_contra hf
      exact no_prime_multiple_before_double hp hodd hf _ (last_mem_history _) (dvd_refl (src j))
    have hle := (Nat.mul_le_mul_left h (hold j _ hdouble)).trans (hscaled hj)
    exact hgap ⟨src j, hXlt, hp, hocc, by simpa only [← Nat.mul_assoc, Nat.mul_comm h 2] using hle⟩
  have shape (j : ℕ) (hj : j ≤ H) := ascending_composite_cofactor (le_max_left d B)
    ((hsrc j).trans_lt (hup j)) (composite j hj) (short ((hsrc j).trans_lt (hup j)))
  let S := (Finset.range (H+1)).image src
  have hsize := bounded_cofactor_record_card_le S C d R (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hr := Finset.mem_range.mp hj
    exact ⟨(by decide : 0 < 2).trans_le (hpos j), (hsrc j).trans (htR (by omega))⟩) (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hr := Finset.mem_range.mp hj
    rcases (shape j (by omega)).2 with h | ⟨s, m, hs, hm, hmd, he⟩
    · exact .inl h
    · exact .inr ⟨s, m, hs, by omega, hmd, he⟩)
  have sep {a b : ℕ} (hb : b ≤ H) (hab : a < b) : src a ≠ src b := by
    intro heq
    have hi : i a = i b := last_injective heq
    have hh := congrArg (fun n => next (terms n)) hi
    have hcap := (hceil a).trans (Nat.add_le_add_left (shape a (by omega)).1 (T a))
    have hdiff := Nat.mul_le_mul_left (C+1) (show a+1 ≤ b by omega)
    rw [Nat.mul_add_one] at hdiff
    have hb' := hup b
    dsimp only [T] at hcap hb'
    omega
  have hinj : Set.InjOn src (↑(Finset.range (H+1)) : Set ℕ) := by
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    exact le_antisymm (le_of_not_gt (fun hg => sep (by omega) hg he.symm))
      (le_of_not_gt (fun hg => sep (by omega) hg he))
  have hcard : S.card = H+1 := (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  change S.card ≤ H at hsize
  omega

private theorem prime_pairs_or_bounded_prime_gaps (d : ℕ) (hd : 2 ≤ d) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = (d+1)*p) ∨
    ∀ h : ℕ, 0 < h → ∃ N : ℕ, ∀ X ≥ N, ∃ p > X, p.Prime ∧
      (∃ i, 1 ≤ i ∧ a i = p) ∧ 2*h*p ≤ (h*d+1)*X := by
  refine (prime_grids_or_bounded_prime_gaps d hd).imp_left ?_
  intro h B
  obtain ⟨p, hB, hp, hgrid⟩ := h B
  exact ⟨p, hB, hp, by simpa only [one_mul] using hgrid 1 (by decide) (by omega),
    hgrid (d+1) (Nat.succ_pos _) le_rfl⟩

/-- A triple-to-quadruple passage at a prime with absent quintuple sets an even
    record at its quadruple. If twice the prime plus one is prime, its first
    multiple starts a double-to-prime-to-triple passage. -/
theorem quadruple_record_and_prime_successor_of_missing_quintuple {p : ℕ}
    (hp : p.Prime) (h3 : 3 ≤ p) (hocc : ∃ i, 1 ≤ i ∧ a i = p)
    (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = 5*p)
    (hpair : ¬ ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p) :
    (∃ n, (terms n).getLastD 0 = p ∧ next (terms n) = 4*p ∧
      ∀ v ∈ terms n, Even v → v < 4*p) ∧
    ((2*p+1).Prime → ∃ i, 3 ≤ i ∧ a i = 2*(2*p+1) ∧
      a (i+1) = 2*p+1 ∧ a (i+2) = 3*(2*p+1)) := by
  obtain ⟨n, _, hnext, hquad, _⟩ := triple_entry_of_missing_quintuple hp h3 hocc hmiss hpair
  have hlast : (terms (n+1)).getLastD 0 = p := by
    simpa only [terms, List.getLastD_concat] using hnext
  have hf : 4*p ∉ terms (n+1) := hquad ▸ (next_fresh (history_wellformed (n+1)).1).2
  have ho := hp.odd_of_ne_two (by omega)
  have hmax (v : ℕ) (hv : v ∈ terms (n+1)) (hev : Even v) : v < 4*p := by
    exact lt_of_not_ge (fun h => hf (even_prefix_at_odd (hlast ▸ ho) hv hev
      (show Even (4*p) from ⟨2*p, by omega⟩) (by omega) h))
  refine ⟨⟨n+1, hlast, hquad, hmax⟩, ?_⟩
  intro hq
  let q := 2*p+1
  have hqodd : Odd q := ⟨p, rfl⟩
  obtain ⟨i, hi, _, hd, _, hiff, hmove⟩ := first_prime_multiple_itinerary (p := q) hq hqodd
  have hpred : 2*q-2 = 4*p := by dsimp [q]; omega
  have hprime : a (i+1) = q := by
    apply hiff.mpr
    rw [hpred]
    refine ⟨n+2, List.mem_append_right _ (List.mem_singleton.mpr hquad.symm), ?_⟩
    intro v hv hev
    rcases List.mem_append.mp hv with h | h
    · exact (hmax v h hev).le
    · exact ((List.mem_singleton.mp h).trans hquad).le
  refine ⟨i, hi, hd, hprime, ?_⟩
  rcases hmove with h | h
  · exact h.2
  · have hbad := hprime.symm.trans h.2
    dsimp [q] at hbad
    omega

/-- If prime/quintuple pairs are bounded, a missing large multiple of three
forces a nearby prime to be visited between its double and its triple. -/
theorem large_missing_triple_forces_double_pulse
    (hbounded : ¬ ∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p) :
    ∃ K : ℕ, ∀ z ≥ K, 3 ∣ z → (¬ ∃ j, 1 ≤ j ∧ a j = z) →
      ∃ p > z/3, p ≤ z ∧ p.Prime ∧ ∃ n, (terms n).getLastD 0 = 2*p ∧
        next (terms n) = p ∧ next (terms (n+1)) = 3*p := by
  classical
  obtain ⟨B, hB⟩ := not_forall.mp hbounded
  have hgaps := (prime_pairs_or_bounded_prime_gaps 4 (by decide)).resolve_left hbounded
  obtain ⟨N, hN⟩ := hgaps 1 (by decide)
  refine ⟨3*(B+N+3), ?_⟩
  intro z hz hd hmiss
  obtain ⟨p, hlo, hp, hocc, hup⟩ := hN (z/3) (by omega)
  have hp3 : 3 ≤ p := by omega
  have hpz : p ≤ z := by omega
  have hfive : ¬ ∃ j, 1 ≤ j ∧ a j = 5*p := fun h =>
    hB ⟨p, by omega, hp, hocc, h⟩
  have hpair : ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p := by
    by_contra hno
    obtain ⟨_, _, _, _, hgrid⟩ := triple_entry_of_missing_quintuple hp hp3 hocc hfive hno
    exact hmiss (hgrid z hpz (by omega) hd)
  obtain ⟨n, hx, hn⟩ := hpair
  refine ⟨p, hlo, hpz, hp, n, hx, hn, ?_⟩
  obtain ⟨i, hi, _, h2, _, _, hmove⟩ :=
    first_prime_multiple_itinerary hp (hp.odd_of_ne_two (by omega))
  have hlast : (terms (i-2)).getLastD 0 = 2*p := by
    rw [← a_add_two_eq_last, show i-2+2 = i by omega, h2]
  have hi' := last_injective (hlast.trans hx.symm)
  have hnext : a (i+1) = p := by
    rw [show i+1 = (n+1)+2 by omega, a_add_two_eq_last]
    simpa only [terms, List.getLastD_concat] using hn
  have hthird : a (i+2) = 3*p :=
    hmove.elim And.right (fun h => by have := h.2; omega)
  rw [show i+2 = (n+2)+2 by omega, a_add_two_eq_last] at hthird
  simpa only [terms, List.getLastD_concat] using hthird


/-- If there are only finitely many transitions from twice a prime to that
prime, arbitrarily large prime/quintuple pairs occur or every sufficiently
large multiple of three occurs. -/
theorem quintuples_or_large_triples_of_finite_double_entries
    (hfinite : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℕ, p.Prime →
      (terms n).getLastD 0 = 2*p → next (terms n) ≠ p) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p) ∨
    ∃ K : ℕ, ∀ z ≥ K, 3 ∣ z → ∃ j, 1 ≤ j ∧ a j = z := by
  classical
  by_cases h : ∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p
  · exact .inl h
  obtain ⟨K, hK⟩ := large_missing_triple_forces_double_pulse h
  obtain ⟨N, hN⟩ := hfinite
  refine .inr ⟨max K (3*(terms N).sum), ?_⟩
  intro z hz hd
  by_contra hzmiss
  obtain ⟨p, hlo, _, hp, n, hx, hn, _⟩ := hK z (by omega) hd hzmiss
  have hlate : N ≤ n := by
    by_contra! hlt
    have hm := mem_history_mono hlt.le (hx ▸ last_mem_history n)
    have := List.le_sum_of_mem hm
    omega
  exact hN n hlate p hp hx hn

open Classical in
/-- In a doubling interval there are at most 36 occurring Sophie Germain
    primes whose quintuples never occur. -/
theorem bounded_missing_quintuples_of_sophie_germain_primes (t : ℕ) (ht : 4 ≤ t) :
    ((Finset.Icc (2*t) (4*t)).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime ∧
      (∃ i, 1 ≤ i ∧ a i = p) ∧ ¬ ∃ i, 1 ≤ i ∧ a i = 5*p)).card ≤ 36 := by
  classical
  let S := (Finset.Icc (2*t) (4*t)).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime ∧
    (∃ i, 1 ≤ i ∧ a i = p) ∧ ¬ ∃ i, 1 ≤ i ∧ a i = 5*p)
  let D (u : ℕ) := (Finset.Icc (2*u) (4*u)).filter (fun p : ℕ => p.Prime ∧
    ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p)
  have pack (u : ℕ) (hu : 4 ≤ u) : (D u).card ≤ 18 := by
    apply bounded_even_prime_entries (L := 2) (t := u) hu
    intro p h
    obtain ⟨hI, hp, n, hx, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    exact ⟨hp, hp.odd_of_ne_two (by omega), hlo, hhi, n, 2, le_rfl, le_rfl,
      hx ▸ (show Even (2*p) from ⟨p, by omega⟩), hx, hn⟩
  let T := S.filter fun p => p ∉ D t
  have hmap : T.card ≤ (D (2*t)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => 2*p+1)
    · intro p hpT
      change 2*p+1 ∈ D (2*t)
      obtain ⟨hpS, hpnot⟩ := Finset.mem_filter.mp (show p ∈ T from hpT)
      obtain ⟨hI, hp, hq, hocc, hmiss⟩ := Finset.mem_filter.mp hpS
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
      have h3 : 3 ≤ p := by omega
      have hpair : ¬∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p :=
        fun h => hpnot (Finset.mem_filter.mpr ⟨hI, hp, h⟩)
      obtain ⟨i, hi, hd, hn, _⟩ :=
        (quadruple_record_and_prime_successor_of_missing_quintuple hp h3 hocc hmiss hpair).2 hq
      obtain ⟨w, hw⟩ := hp.odd_of_ne_two (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq, i-2, ?_, ?_⟩
      · exact (a_add_two_eq_last _).symm.trans ((show i-2+2 = i by omega) ▸ hd)
      · have h := a_add_two_eq_last (i-2+1)
        simp only [terms, List.getLastD_concat] at h
        rw [show i-2+1+2 = i+1 by omega, hn] at h
        exact h.symm
    · intro p _ q _ he
      dsimp at he
      omega
  have hsub : S ⊆ D t ∪ T := by
    intro p hp
    by_cases hd : p ∈ D t
    · exact Finset.mem_union_left _ hd
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩)
  have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := pack t ht
  have h2 := pack (2*t) (by omega)
  change S.card ≤ 36
  omega

/-- Below an omitted multiple of d, a run sharing factors with d must end at a
term divisible by both a prime of d and a prime outside d. -/
theorem small_escape_at_missing {k d i : ℕ} (hd : d ∣ k) (hmiss : ¬ ∃ t, 1 ≤ t ∧ a t = k)
    (hi : (terms i).getLastD 0 < k) (hg : 1 < ((terms i).getLastD 0).gcd d) :
    ∃ j ≥ i, (terms j).getLastD 0 < k ∧ next (terms j) < k ∧
      1 < ((terms j).getLastD 0).gcd d ∧ (next (terms j)).gcd d = 1 ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ (terms j).getLastD 0 ∧ p ∣ d ∧
        q ∣ (terms j).getLastD 0 ∧ q ∣ next (terms j) ∧ ¬q ∣ d := by
  let x (n : ℕ) := (terms n).getLastD 0
  have step (j : ℕ) : x (j+1) = next (terms j) := by simp only [x, terms, List.getLastD_concat]
  have hkpos : 0 < k := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hkpos
  have escape : ∃ j ≥ i, x j < k ∧ next (terms j) < k ∧
      1 < (x j).gcd d ∧ (next (terms j)).gcd d = 1 := by
    by_contra hno
    have stay (t : ℕ) : x (i+t) < k ∧ 1 < (x (i+t)).gcd d := by
      induction t with
      | zero => exact ⟨hi, hg⟩
      | succ t ih =>
        obtain ⟨hx, hfactor⟩ := ih
        have hsmall : next (terms (i+t)) < k := by
          by_contra! hle
          apply hmiss (occurs_of_upward_step (i+t) k hkpos _ (hx.trans_le hle) hle)
          exact hfactor.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hkpos)
            (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hd) (Nat.gcd_dvd_left _ _)))
        have hne : (next (terms (i+t))).gcd d ≠ 1 :=
          fun h => hno ⟨i+t, by omega, hx, hsmall, hfactor, h⟩
        have hpos := Nat.gcd_pos_of_pos_right (next (terms (i+t))) hdpos
        rw [Nat.add_succ, step]
        exact ⟨hsmall, by omega⟩
    obtain ⟨N, hN⟩ := last_eventually_gt k
    exact (stay N).1.not_gt (hN (i+N) (by omega))
  obtain ⟨j, hj, hsource, htarget, hsourceg, htargetg⟩ := escape
  have hpos := (next_fresh (history_wellformed j).1).1
  have hedge : 1 < (next (terms j)).gcd (x j) :=
    (powpred_direction (L := terms j) rfl (by omega)).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hsourceg.ne'
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hedge.ne'
  have hqtarget := hqd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨j, hj, hsource, htarget, hsourceg, htargetg, p, q, hp, hq,
    hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _),
    hqd.trans (Nat.gcd_dvd_right _ _), hqtarget, ?_⟩
  intro hqk
  exact hq.not_dvd_one (htargetg ▸ Nat.dvd_gcd hqtarget hqk)

/-- A fresh p-multiple below k forces k once the prefix contains every smaller
p-multiple having a prime divisor different from p. -/
theorem occurs_of_mixed_multiples_used {k p n : ℕ} (hp : p.Prime) (hd : p ∣ k)
    (hs : p ∣ next (terms n)) (hbelow : next (terms n) < k)
    (hused : ∀ u < k, p ∣ u → (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ u) → u ∈ terms n) :
    ∃ t, 1 ≤ t ∧ a t = k := by
  by_contra hmiss
  have hlast : (terms (n+1)).getLastD 0 = next (terms n) := by
    simp only [terms, List.getLastD_concat]
  have hg : 1 < ((terms (n+1)).getLastD 0).gcd p := by
    rw [hlast, Nat.gcd_eq_right hs]
    exact hp.one_lt
  obtain ⟨j, hj, hu, _, _, _, r, q, hr, hq, hru, hrp, hqu, _, hqnd⟩ :=
    small_escape_at_missing hd hmiss (hlast ▸ hbelow) hg
  have heq : r = p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
  have hne : q ≠ p := fun h => hqnd (h ▸ dvd_refl p)
  have hm := hused _ hu (heq ▸ hru) ⟨q, hq, hne, hqu⟩
  rcases mem_history_index hm with hone | ⟨i, hi, he⟩
  · have := (history_wellformed j).1
    omega
  · have := last_injective he
    omega

private theorem odd_descent_escape {k d n : ℕ} (hk : 1 < k) (hd : d ∣ k)
    (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = k) (hstart : k < (terms n).getLastD 0)
    (ho : Odd ((terms n).getLastD 0)) (hg : 1 < ((terms n).getLastD 0).gcd d)
    (heven : ∀ v, 0 < v → v < (terms n).getLastD 0 → Even v → v ∈ terms n) :
    ∃ j ≥ n, (terms j).getLastD 0 ≤ (terms n).getLastD 0 ∧
      Odd ((terms j).getLastD 0) ∧ Odd (next (terms j)) ∧ k < next (terms j) ∧
      next (terms j) < (terms j).getLastD 0 ∧ 1 < ((terms j).getLastD 0).gcd d ∧
      (next (terms j)).Coprime d := by
  let x (j : ℕ) := (terms j).getLastD 0
  have step (j : ℕ) : x (j+1) = next (terms j) := by simp only [x, terms, List.getLastD_concat]
  have hkpos : 0 < k := by omega
  have hdpos := Nat.pos_of_dvd_of_pos hd hkpos
  by_contra hno
  have stay (t : ℕ) : k < x (n+t) ∧ x (n+t) ≤ x n ∧
      Odd (x (n+t)) ∧ 1 < (x (n+t)).gcd d := by
    induction t with
    | zero => exact ⟨hstart, le_rfl, ho, hg⟩
    | succ t ih =>
      obtain ⟨hlo, hbound, hodd, hfactor⟩ := ih
      let j := n+t
      have hj : n ≤ j := Nat.le_add_right _ _
      have hsource : 1 < k.gcd (x j) :=
        hfactor.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hkpos)
          (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hd) (Nat.gcd_dvd_left _ _)))
      have hf := (next_fresh (history_wellformed j).1).2
      have hne : x j ≠ next (terms j) := fun h => hf (h ▸ last_mem_history j)
      have hdown : next (terms j) < x j := by
        by_contra! hle
        exact hmiss (occurs_of_upward_step j k hkpos hsource
          (lt_of_le_of_ne hle hne) (hlo.le.trans hle))
      have habove : k < next (terms j) :=
        lt_of_not_ge (fun h => hmiss (occurs_of_downward_step j k hkpos hsource h hlo.le))
      have hyodd : Odd (next (terms j)) := Nat.not_even_iff_odd.mp fun h =>
        hf (mem_history_mono hj (heven _ (hkpos.trans habove) (hdown.trans_le hbound) h))
      have hcop : ¬(next (terms j)).Coprime d :=
        fun h => hno ⟨j, hj, hbound, hodd, hyodd, habove, hdown, hfactor, h⟩
      have hpos := Nat.gcd_pos_of_pos_right (next (terms j)) hdpos
      change (next (terms j)).gcd d ≠ 1 at hcop
      rw [Nat.add_succ, step]
      exact ⟨habove, hdown.le.trans hbound, hyodd, show 1 < (next (terms j)).gcd d by omega⟩
  obtain ⟨N, hN⟩ := last_eventually_gt (x n)
  exact (stay N).2.1.not_gt (hN (n+N) (by omega))

/-- A missing odd number forces arbitrarily high edges whose common odd prime
lies outside any chosen nontrivial divisor of the missing number. -/
theorem high_odd_escape_of_missing {k d : ℕ} (hk : 1 < k) (ho : Odd k)
    (hd : 1 < d) (hdk : d ∣ k) (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = k) (B : ℕ) :
    ∃ n q : ℕ, let u := (terms n).getLastD 0; let v := next (terms n)
      B+k < u ∧ B+k < v ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ d ∧ q ∣ u ∧ q ∣ v ∧
        ((u < v ∧ u.Coprime d ∧ Odd v ∧ k ∣ v) ∨
          (v < u ∧ Odd u ∧ Odd v ∧ 1 < u.gcd d ∧ v.Coprime d)) := by
  obtain ⟨N, hN⟩ := last_eventually_gt (B+k)
  have high (n : ℕ) (hn : N ≤ n) : B+k < next (terms n) := by
    simpa only [terms, List.getLastD_concat] using hN (n+1) (by omega)
  have factor (n : ℕ) (hv : Odd (next (terms n)))
      (hcop : ((terms n).getLastD 0).Coprime d ∨ (next (terms n)).Coprime d) :
      ∃ q : ℕ, q.Prime ∧ Odd q ∧ ¬ q ∣ d ∧ q ∣ (terms n).getLastD 0 ∧ q ∣ next (terms n) := by
    let u := (terms n).getLastD 0
    let v := next (terms n)
    have hvpos : 0 < v := lt_of_lt_of_le (by decide) (next_fresh (history_wellformed n).1).1
    have hg : 1 < v.gcd u := (powpred_direction (L := terms n) (x := v) rfl hvpos).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
    obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : v.gcd u ≠ 1)
    have hqu := hdiv.trans (Nat.gcd_dvd_right v u)
    have hqv := hdiv.trans (Nat.gcd_dvd_left v u)
    have avoid {w : ℕ} (hc : w.Coprime d) (hw : q ∣ w) : ¬ q ∣ d := by
      intro h
      exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hw h)
    exact ⟨q, hq, hv.of_dvd_nat hqv, hcop.elim (fun h => avoid h hqu) (fun h => avoid h hqv),
      hqu, hqv⟩
  obtain ⟨t, ht, hlarge, hodd, hmult⟩ := odd_multiples_unbounded k ((terms N).sum+2) ho
  obtain ⟨j, hj⟩ := index_of_occurrence (show 1 < a t by omega) ⟨t, ht, rfl⟩
  have hNj : N < j := by
    by_contra! hle
    have hm := mem_history_mono hle (hj ▸ last_mem_history j)
    have := List.le_sum_of_mem hm
    omega
  cases j with
  | zero => omega
  | succ i =>
    have hstart : N ≤ i := by omega
    have hentry : next (terms i) = a t := by simpa only [terms, List.getLastD_concat] using hj
    rcases powpred_direction hentry (by omega) with hdown | ⟨hup, _⟩
    · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
      obtain ⟨e, hem, he, _, hei⟩ := even_witness_before_odd hentry hodd (by omega)
      have hbefore (v : ℕ) (hv : 0 < v) (hltv : v < (terms (i+1)).getLastD 0)
          (hev : Even v) : v ∈ terms (i+1) := by
        apply even_prefix_at_odd (hj ▸ hodd) (mem_history_mono (Nat.le_succ i) hem) he hev hv
        exact ((hj ▸ hltv).trans (hei hlt)).le
      have hdcur : 1 < ((terms (i+1)).getLastD 0).gcd d := by
        rw [hj, Nat.gcd_eq_right (hdk.trans hmult)]
        exact hd
      obtain ⟨n, hn, _, huodd, hvodd, _, hvu, hdu, hvco⟩ := odd_descent_escape
        hk hdk hmiss (by have := hN (i+1) (by omega); omega) (hj ▸ hodd) hdcur hbefore
      obtain ⟨q, hq, hqo, hqd, hqu, hqv⟩ := factor n hvodd (.inr hvco)
      exact ⟨n, q, hN n (by omega), high n (by omega), hq, hqo, hqd, hqu, hqv,
        .inr ⟨hvu, huodd, hvodd, hdu, hvco⟩⟩
    · have huco : ((terms i).getLastD 0).Coprime d := by
        by_contra hnot
        let g := ((terms i).getLastD 0).gcd d
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
        have hg : 1 < g := by
          have hne : g ≠ 1 := hnot
          omega
        have hgk : g ∣ k := (Nat.gcd_dvd_right _ _).trans hdk
        have hgc := hg.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < k))
          (Nat.dvd_gcd hgk (Nat.gcd_dvd_left ((terms i).getLastD 0) d)))
        exact hmiss (occurs_of_upward_step i k (by omega) hgc (hentry ▸ hup)
          (by have := high i hstart; omega))
      have hvo : Odd (next (terms i)) := hentry ▸ hodd
      obtain ⟨q, hq, hqo, hqd, hqu, hqv⟩ := factor i hvo (.inl huco)
      exact ⟨i, q, hN i hstart, high i hstart, hq, hqo, hqd, hqu, hqv,
        .inl ⟨hentry ▸ hup, huco, hvo, hentry ▸ hmult⟩⟩

/-- A finite set containing the initial value certifies that every eligible
    odd descent above k preserves a common factor with k. -/
def ClosedOddDescent (k b : ℕ) : Prop :=
  ∃ S : Finset ℕ, b ∈ S ∧ (∀ t ∈ S, 1 < k.gcd t) ∧
    ∀ t ∈ S, ∀ y : ℕ, k < y → y < t → Odd y → 1 < y.gcd t → y ∈ S

theorem minFac_pred_occurs_of_closed_descent {x k : ℕ} (ho : Odd x) (hk : 0 < k)
    (hxk : k + 2*x.minFac = x) (hocc : ∃ t, 1 ≤ t ∧ a t = x)
    (hclose : ClosedOddDescent k (k+x.minFac+2)) :
    ∃ t, 1 ≤ t ∧ a t = k := by
  by_contra hnever
  have hf (i : ℕ) : k ∉ terms i := fun h => hnever (occurs_of_mem h)
  let d := x.minFac
  have hd : 0 < d := Nat.minFac_pos x
  change k + 2*d = x at hxk
  have hpred : x-2*d = k := by omega
  obtain ⟨n, hx⟩ := index_of_occurrence (by omega : 1 < x) hocc
  rcases minFac_next_cases hx ho (by change 2*d < x; omega)
    (hpred ▸ hf n) with hhit | ⟨hskip, hev⟩
  · apply hf (n+1)
    exact List.mem_append_right _ (List.mem_singleton.mpr (hhit.trans hpred).symm)
  have hrecord : x-d ∈ terms (n+1) :=
    List.mem_append_right _ (List.mem_singleton.mpr hskip.symm)
  have hmax (v : ℕ) (hv : v ∈ terms (n+1)) (he : Even v) : v ≤ x-d := by
    rcases List.mem_append.mp hv with h | h
    · exact (hev v h he).le
    · exact ((List.mem_singleton.mp h).trans hskip).le
  have hdo : Odd d := ho.of_dvd_nat (Nat.minFac_dvd x)
  have he : Even (x-d) := by
    obtain ⟨u, hu⟩ := ho
    obtain ⟨v, hv⟩ := hdo
    exact ⟨u-v, by omega⟩
  obtain ⟨m, _, hm, hfull⟩ := after_even_record (by omega : 0 < x-d) he hrecord hmax
  let b := k+d+2
  have hb : x-d+2 = b := by dsimp [b]; omega
  rw [hb] at hm hfull
  obtain ⟨S, hbS, hcomp, hclosed⟩ := hclose
  have descend (t i : ℕ) (hi : m ≤ i) (hcur : (terms i).getLastD 0 = t)
      (hkt : k < t) (htb : t ≤ b) (htS : t ∈ S) : False := by
    induction t using Nat.strong_induction_on generalizing i with
    | h t ih =>
      let y := next (terms i)
      have hc : k ∈ below (terms i) := by
        simp only [below, Finset.mem_filter, Finset.mem_range, hcur]
        exact ⟨hkt, hk, hf i, hcomp t htS⟩
      have hsup : y = (below (terms i)).sup id := by
        simp only [y, next, if_pos (show (below (terms i)).Nonempty from ⟨k, hc⟩)]
      have hym : y ∈ below (terms i) := by
        rw [hsup]
        simpa using Finset.sup_mem_of_nonempty (f := id) ⟨k, hc⟩
      have hky : k ≤ y := hsup ▸ Finset.le_sup (f := id) hc
      obtain ⟨hyt, hypos, hyfresh, hyg⟩ := (show y < t ∧ 0 < y ∧ y ∉ terms i ∧
          1 < y.gcd t by simpa only [below, Finset.mem_filter, Finset.mem_range, hcur] using hym)
      have hyo : Odd y := Nat.not_even_iff_odd.mp fun hey =>
        hyfresh (mem_history_mono hi (hfull y hypos (hyt.trans_le htb) hey))
      have hnext : (terms (i+1)).getLastD 0 = y := by
        simp only [terms, List.getLastD_concat, y]
      have hlt : k < y := lt_of_le_of_ne hky fun h =>
        hf (i+1) (h ▸ hnext ▸ last_mem_history (i+1))
      exact ih y hyt (i+1) (by omega) hnext hlt (hyt.le.trans htb)
        (hclosed t htS y hlt hyt hyo hyg)
  exact descend b m le_rfl hm (by dsimp [b]; omega) le_rfl hbS

private theorem closed_descent_at_seven {k : ℕ} (hk : Odd k) (h21 : 21 ∣ k)
    (h5 : k%5 ≠ 1) : ClosedOddDescent k (k+9) := by
  obtain ⟨a, ha⟩ := hk
  refine ⟨{k+9, k+6}, by simp, ?_, ?_⟩
  · intro t ht
    have hv : t = k+9 ∨ t = k+6 := by simpa using ht
    have hd : 3 ∣ k.gcd t := Nat.dvd_gcd (by omega) (by omega)
    have hp : 0 < k.gcd t := Nat.gcd_pos_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd hp hd)
  · intro t ht y hlo hhi hy hg
    have hchoice : t = k+9 ∨ t = k+6 := by simpa using ht
    obtain ⟨c, hc⟩ := hy
    have hdy := Nat.gcd_dvd_left y t
    have hdt := Nat.gcd_dvd_right y t
    have hd : y.gcd t ∣ t-y := Nat.dvd_sub hdt hdy
    have hle := Nat.le_of_dvd (by omega : 0 < t-y) hd
    have hcap : y.gcd t ≤ 8 := by omega
    have heq : y = k+6 := by
      generalize he : y.gcd t = g at hdy hdt hcap hg
      interval_cases g <;> omega
    simp [heq]

private theorem minFac_at_seven {k : ℕ} (hk : Odd k) (h21 : 21 ∣ k)
    (h5 : k%5 ≠ 1) : (k+14).minFac = 7 := by
  obtain ⟨a, ha⟩ := hk
  have hle : (k+14).minFac ≤ 7 := Nat.minFac_le_of_dvd (by decide) (by omega)
  have hdiv := Nat.minFac_dvd (k+14)
  have hlo := (Nat.minFac_prime (by omega : k+14 ≠ 1)).two_le
  generalize he : (k+14).minFac = d at *
  interval_cases d <;> omega

private theorem closedOddDescent_of_prime_factors {k b : ℕ} (hcomp : 1 < k.gcd b)
    (hfac : ∀ r : ℕ, r.Prime → Odd r → r ∣ b → b-k ≤ r) : ClosedOddDescent k b := by
  refine ⟨{b}, by simp, ?_, ?_⟩
  · intro t ht
    simpa only [Finset.mem_singleton.mp ht] using hcomp
  · intro t ht y hlo hhi hodd hg
    have ht' := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hry := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrb := hrg.trans (Nat.gcd_dvd_right _ _)
    have hlow := hfac r hr (hodd.of_dvd_nat hry) hrb
    have hhigh := Nat.le_of_dvd (Nat.sub_pos_of_lt hhi) (Nat.dvd_sub hrb hry)
    omega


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

/-- On the original target, the only remaining cases are odd integers. -/
theorem coverage_iff_odd :
    (type_of% @OMA.S_oeis_a386482.main) ↔
      ∀ k : ℕ, Odd k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  constructor
  · intro h k hk
    exact h k (by obtain ⟨u, hu⟩ := hk; omega)
  · intro h k hk
    rcases Nat.even_or_odd k with he | ho
    · exact all_positive_evens_occur k hk he
    · exact h k ho

/-- Covering the odd integers above one other than three times a prime suffices. -/
theorem coverage_iff_remaining_odds :
    (type_of% @OMA.S_oeis_a386482.main) ↔
      ∀ k : ℕ, 1 < k → Odd k → (∀ p : ℕ, p.Prime → k ≠ 3*p) →
        ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  constructor
  · intro h k hk _ _
    exact h k hk.le
  · intro h
    apply coverage_iff_odd.mpr
    intro k hk
    by_cases hone : k = 1
    · exact ⟨1, by decide, hone.symm⟩
    have hkpos : 1 < k := by obtain ⟨u, hu⟩ := hk; omega
    by_cases ht : ∃ p : ℕ, p.Prime ∧ k = 3*p
    · obtain ⟨p, hp, rfl⟩ := ht
      have ho := hp.odd_of_ne_two (by rintro rfl; exact (by decide : ¬Odd (3*2 : ℕ)) hk)
      apply triple_of_odd_prime_occurs hp ho
      apply h p hp.one_lt ho
      intro q hq he
      exact Nat.not_prime_mul (by decide : (3 : ℕ) ≠ 1) hq.ne_one (he ▸ hp)
    · exact h k hkpos hk (fun p hp he => ht ⟨p, hp, he⟩)

private theorem cofactor_decreases_of_prime_transfers {k p q : ℕ} (hk : Odd k)
    (hp : p.Prime) (hpo : Odd p) (hpk : p ∣ k) (hm : (k+2*p).minFac = p)
    (hg : 1 < k.gcd (p+2)) (hq : q.Prime) (hqo : Odd q) (hqk : q ∣ k+2*p)
    (hg' : 1 < (k+2*p).gcd (q+2)) : (k+2*p)/q < k/p := by
  let m := k/p
  have hmul : m*p = k := Nat.div_mul_cancel hpk
  have hmo : Odd m := hk.of_dvd_nat (hmul ▸ dvd_mul_right m p)
  have pfree {r : ℕ} (hr : r.Prime) (hd : r ∣ p+2) : ¬r ∣ p := by
    intro h
    have hgcd : p.gcd (p+2) = 1 := by
      rw [Nat.gcd_self_add_right]
      exact hpo.coprime_two_right
    exact hr.not_dvd_one (hgcd ▸ Nat.dvd_gcd h hd)
  obtain ⟨s, hs, hsg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hsk := hsg.trans (Nat.gcd_dvd_left _ _)
  have hst := hsg.trans (Nat.gcd_dvd_right _ _)
  have hso := hk.of_dvd_nat hsk
  have hsm := (hs.dvd_mul.mp (hmul ▸ hsk)).resolve_right (pfree hs hst)
  have hthree : 3 ≤ s := by obtain ⟨u, hu⟩ := hso; have := hs.two_le; omega
  have hmd : m+2 ∣ k+2*p := ⟨p, by rw [← hmul]; ring⟩
  have hmlow : p ≤ m+2 := hm ▸ Nat.minFac_le_of_dvd (Nat.succ_lt_succ (Nat.succ_pos m)) hmd
  obtain ⟨u, hu⟩ := hpo
  obtain ⟨v, hv⟩ := hmo
  have hsize : p < m := by
    by_contra! hle
    have hgap : 2*s ∣ p+2-m := hso.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd
      (by omega) (Nat.dvd_sub hst hsm)
    have := Nat.le_of_dvd (by omega : 0 < p+2-m) hgap
    omega
  have hqne : q ≠ p := by
    intro he
    subst q
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg'.ne'
    have hrx := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrt := hrg.trans (Nat.gcd_dvd_right _ _)
    have hro := (show Odd (p+2) from ⟨u+1, by omega⟩).of_dvd_nat hrt
    obtain ⟨w, hw⟩ := hro
    have hrlow : p ≤ r := hm ▸ Nat.minFac_le_of_dvd hr.one_lt hrx
    have hrhigh := Nat.le_of_dvd (hp.pos.trans_le (Nat.le_add_right p 2)) hrt
    have hrne : r ≠ p := fun h => pfree hr hrt (h ▸ dvd_refl p)
    have hrval : r = p+2 := by omega
    have hsval : s = p+2 := ((Nat.dvd_prime (hrval ▸ hr)).mp hst).resolve_left hs.ne_one
    have has : s ∣ k+2*p := (hsval.trans hrval.symm) ▸ hrx
    have hd : s ∣ 2*p := by simpa using Nat.dvd_sub has hsk
    have htwo := (hs.dvd_mul.mp hd).resolve_right (pfree hs hst)
    have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  have hpq : p ≤ q := hm ▸ Nat.minFac_le_of_dvd hq.one_lt hqk
  obtain ⟨w, hw⟩ := hqo
  have hgap : p+2 ≤ q := by omega
  apply (Nat.div_lt_iff_lt_mul hq.pos).mpr
  change k+2*p < m*q
  calc
    k+2*p < k+2*m := by omega
    _ = m*(p+2) := by rw [Nat.mul_add, hmul, Nat.mul_comm m 2]
    _ ≤ m*q := Nat.mul_le_mul_left m hgap

/-- A step reducing the occurrence of an odd k to the occurrence of k + 2p.
All conditions concern divisibility and a finite set of smaller candidates. -/
def PrimePredecessorStep (k p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ p ∣ k ∧ (k+2*p).minFac = p ∧ ClosedOddDescent k (k+p+2)

private theorem PrimePredecessorStep.gcd_gap {k p : ℕ} (ht : PrimePredecessorStep k p) :
    1 < k.gcd (p+2) := by
  obtain ⟨_, _, _, _, S, hb, hcomp, _⟩ := ht
  simpa only [Nat.add_assoc, Nat.gcd_self_add_right] using hcomp _ hb

theorem PrimePredecessorStep.occurs {k p : ℕ} (ht : PrimePredecessorStep k p)
    (hk : Odd k) (hocc : ∃ n, 1 ≤ n ∧ a n = k+2*p) : ∃ n, 1 ≤ n ∧ a n = k := by
  obtain ⟨_, _, _, hmin, hc⟩ := ht
  have hpos : 0 < k := by obtain ⟨b, hb⟩ := hk; omega
  have ho : Odd (k+2*p) := hk.add_even ⟨p, by omega⟩
  exact minFac_pred_occurs_of_closed_descent ho hpos (by rw [hmin]) hocc (by rwa [hmin])

theorem PrimePredecessorStep.of_prime_factors {k p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ k) (hm : (k+2*p).minFac = p) (hg : 1 < k.gcd (k+p+2))
    (hr : ∀ r : ℕ, r.Prime → Odd r → r ∣ k+p+2 → p+2 ≤ r) : PrimePredecessorStep k p :=
  ⟨hp, ho, hd, hm, closedOddDescent_of_prime_factors hg (fun r hpr hor hdr => by
    have := hr r hpr hor hdr
    omega)⟩

/-- Every odd multiple of fifteen transfers to the integer six above it. -/
theorem primePredecessorStep_at_three {k : ℕ} (hk : Odd k) (h15 : 15 ∣ k) :
    PrimePredecessorStep k 3 := by
  obtain ⟨u, hu⟩ := hk
  have hm : (k+6).minFac = 3 := by
    have hle : (k+6).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by omega)
    have hd := Nat.minFac_dvd (k+6)
    have hlo := (Nat.minFac_prime (by omega : k+6 ≠ 1)).two_le
    generalize he : (k+6).minFac = d at *
    interval_cases d <;> omega
  apply PrimePredecessorStep.of_prime_factors (by decide) (by decide) (by omega) hm
  · exact (by decide : 1 < 5).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd (by omega) (by omega)))
  · intro r hr hro hrd
    have hr2 := hr.two_le
    obtain ⟨w, hw⟩ := hro
    by_contra! hsmall
    have he : r = 3 := by omega
    rw [he] at hrd
    have hk3 := (by decide : 3 ∣ 15).trans h15
    have hbad : 3 ∣ 5 := by simpa [Nat.add_assoc] using Nat.dvd_sub hrd hk3
    exact (by decide : ¬ 3 ∣ 5) hbad

/-- Odd multiples of thirty-five outside residue two modulo three transfer by ten. -/
theorem primePredecessorStep_at_five {k : ℕ} (hk : Odd k) (h35 : 35 ∣ k)
    (h3 : k % 3 ≠ 2) : PrimePredecessorStep k 5 := by
  obtain ⟨u, hu⟩ := hk
  have hm : (k+10).minFac = 5 := by
    have hle : (k+10).minFac ≤ 5 := Nat.minFac_le_of_dvd (by decide) (by omega)
    have hd := Nat.minFac_dvd (k+10)
    have hlo := (Nat.minFac_prime (by omega : k+10 ≠ 1)).two_le
    generalize he : (k+10).minFac = d at *
    interval_cases d <;> omega
  apply PrimePredecessorStep.of_prime_factors (by decide) (by decide) (by omega) hm
  · exact (by decide : 1 < 7).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd (by omega) (by omega)))
  · intro r hr hro hrd
    have hr2 := hr.two_le
    obtain ⟨w, hw⟩ := hro
    by_contra! hsmall
    rcases (show r = 3 ∨ r = 5 by omega) with rfl | rfl <;> omega

/-- A step at 7 uses two possible values above k. -/
theorem primePredecessorStep_at_seven {k : ℕ} (hk : Odd k) (h21 : 21 ∣ k)
    (h5 : k%5 ≠ 1) : PrimePredecessorStep k 7 :=
  ⟨by decide, by decide, (by omega), minFac_at_seven hk h21 h5, closed_descent_at_seven hk h21 h5⟩

private theorem transfer_cofactor_decreases {k p q : ℕ} (hk : Odd k)
    (h : PrimePredecessorStep k p) (h' : PrimePredecessorStep (k+2*p) q) :
    (k+2*p)/q < k/p :=
  cofactor_decreases_of_prime_transfers hk h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.gcd_gap
    h'.1 h'.2.1 h'.2.2.1 h'.gcd_gap

/-- In the original conjecture it suffices to cover the odd integers admitting
no prime predecessor step. Consecutive transfers strictly decrease the cofactor. -/
theorem coverage_iff_no_prime_predecessor_step :
    (type_of% @OMA.S_oeis_a386482.main) ↔
      ∀ k : ℕ, Odd k → (∀ p, ¬ PrimePredecessorStep k p) → ∃ n, 1 ≤ n ∧ a n = k := by
  constructor
  · intro h k hk _
    exact h k (by obtain ⟨u, hu⟩ := hk; omega)
  · intro h
    apply coverage_iff_odd.mpr
    have descend (m : ℕ) : ∀ k p : ℕ, k/p = m → Odd k → PrimePredecessorStep k p →
        ∃ n, 1 ≤ n ∧ a n = k := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro k p he hk ht
        have ho : Odd (k+2*p) := hk.add_even ⟨p, by omega⟩
        apply ht.occurs hk
        by_cases hstep : ∃ q, PrimePredecessorStep (k+2*p) q
        · obtain ⟨q, hq⟩ := hstep
          exact ih _ (he ▸ transfer_cofactor_decreases hk ht hq) _ q rfl ho hq
        · exact h _ ho (fun q hq => hstep ⟨q, hq⟩)
    intro k hk
    by_cases hstep : ∃ p, PrimePredecessorStep k p
    · obtain ⟨p, hp⟩ := hstep
      exact descend _ k p rfl hk hp
    · exact h k hk (fun p hp => hstep ⟨p, hp⟩)

/-- To cover all positive integers it suffices to cover odd primes and the odd
composites left after the triple, prime-power predecessor and finite descent rules. -/
theorem coverage_iff_remaining_odd_composites :
    (type_of% @OMA.S_oeis_a386482.main) ↔
      (∀ p : ℕ, p.Prime → Odd p → ∃ n, 1 ≤ n ∧ a n = p) ∧
      (∀ k : ℕ, 1 < k → Odd k → ¬ k.Prime →
        (∀ p : ℕ, p.Prime → k ≠ 3*p) →
        (∀ q e : ℕ, q.Prime → Odd q → 2 ≤ e → k ≠ q^e - 2*q) →
        (∀ p : ℕ, ¬ PrimePredecessorStep k p) → ∃ n, 1 ≤ n ∧ a n = k) := by
  constructor
  · intro h
    exact ⟨fun p hp _ => h p hp.one_lt.le, fun k hk _ _ _ _ _ => h k hk.le⟩
  · rintro ⟨hpr, hrest⟩
    have triple {k p : ℕ} (ho : Odd k) (hp : p.Prime) (he : k = 3*p) :
        ∃ n, 1 ≤ n ∧ a n = k := by
      subst k
      have hop := ho.of_dvd_nat (dvd_mul_left p 3)
      exact triple_of_odd_prime_occurs hp hop (hpr p hp hop)
    have powers (q e : ℕ) (hq : q.Prime) (ho : Odd q) (he : 2 ≤ e) :
        ∃ n, 1 ≤ n ∧ a n = q^e := by
      by_cases ht : ∃ p : ℕ, p.Prime ∧ q^e = 3*p
      · obtain ⟨p, hp, h⟩ := ht
        exact triple (ho.pow) hp h
      have hsize : 1 < q^e := one_lt_pow₀ hq.one_lt (by omega)
      by_cases hp : (q^e).Prime
      · exact hpr _ hp ho.pow
      apply hrest _ hsize ho.pow hp (fun p hp h => ht ⟨p, hp, h⟩)
      · intro p a hp hop ha
        exact prime_power_ne_odd_prime_power_pred hq hp hop he ha
      · intro p h
        have hpq := ((Nat.dvd_prime hq).mp (h.1.dvd_of_dvd_pow h.2.2.1)).resolve_left h.1.ne_one
        subst p
        obtain ⟨s, hs, hsg⟩ := Nat.exists_prime_and_dvd h.gcd_gap.ne'
        have hs1 := hsg.trans (Nat.gcd_dvd_left _ _)
        have hs2 := hsg.trans (Nat.gcd_dvd_right _ _)
        have hsq := ((Nat.dvd_prime hq).mp (hs.dvd_of_dvd_pow hs1)).resolve_left hs.ne_one
        subst s
        have htwo : q ∣ 2 := by simpa using Nat.dvd_sub hs2 (dvd_refl q)
        exact hq.not_dvd_one (ho.coprime_two_right.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) htwo)
    apply coverage_iff_no_prime_predecessor_step.mpr
    intro k ho hstop
    by_cases hone : k = 1
    · exact ⟨1, by decide, hone.symm⟩
    have hk : 1 < k := by obtain ⟨u, hu⟩ := ho; omega
    by_cases hp : k.Prime
    · exact hpr _ hp ho
    by_cases ht : ∃ p : ℕ, p.Prime ∧ k = 3*p
    · obtain ⟨p, hp, h⟩ := ht
      exact triple ho hp h
    by_cases hs : ∃ q e : ℕ, q.Prime ∧ Odd q ∧ 2 ≤ e ∧ k = q^e - 2*q
    · obtain ⟨q, e, hq, hqo, he, rfl⟩ := hs
      exact odd_prime_power_pred_occurs hq hqo he (powers q e hq hqo he)
    exact hrest _ hk ho hp (fun p hp h => ht ⟨p, hp, h⟩)
      (fun q e hq hqo he h => hs ⟨q, e, hq, hqo, he, h⟩) hstop

private theorem least_odd_multiple_ascent {n p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hom : Odd m) (hm : 1 < m) (hn : next (terms n) = m*p)
    (hu : (terms n).getLastD 0 < m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+2)) :
    m.Prime ∧ p < m ∧ next (terms (n+1)) = m*p-p ∧
      ∀ v ∈ terms (n+1), Even v → v < m*p-p := by
  have hprod : 0 < m*p := Nat.mul_pos (by omega) hp.pos
  have hmiss : p ∉ terms (n+2) := by
    simpa using hmin 1 (by decide) (by decide) hm
  have hup : (terms n).getLastD 0 < next (terms n) := hn ▸ hu
  have hg : 1 < (m*p).gcd ((terms n).getLastD 0) :=
    (powpred_direction hn hprod).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : (m*p).gcd ((terms n).getLastD 0) ≠ 1)
  have hsrc := hdiv.trans (Nat.gcd_dvd_right _ _)
  have force {z : ℕ} (hz : 0 < z) (hle : z ≤ m*p) (hd : r ∣ z) :
      z ∈ terms (n+2) := by
    apply mem_history_mono (m := n+1) (by omega)
    exact mem_of_upward_step n z hz (hr.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz) (Nat.dvd_gcd hd hsrc))) hup (hn ▸ hle)
  have hrm : r ∣ m := (hr.dvd_mul.mp (hdiv.trans (Nat.gcd_dvd_left _ _))).resolve_right
    (fun h => hmiss (force hp.pos (by simpa using Nat.mul_le_mul_right p hm.le) h))
  have hmeq : r = m := by
    apply le_antisymm (Nat.le_of_dvd (by omega) hrm)
    by_contra! hlt
    exact hmin r hr.pos (hom.of_dvd_nat hrm) hlt
      (force (Nat.mul_pos hr.pos hp.pos) (Nat.mul_le_mul_right p hlt.le) (dvd_mul_right r p))
  have hmp : m.Prime := hmeq ▸ hr
  have hpm : p < m := by
    by_contra! hle
    obtain ⟨j, hjo, hj, hnext⟩ := odd_factor_after_semiprime_ascent hmp hp hom hop hle hn hu
      (fun h => hmiss (mem_history_mono (by omega : n ≤ n+2) h))
    have hjpos : 0 < j := by obtain ⟨u, hu⟩ := hjo; omega
    apply hmin j hjpos hjo hj
    exact List.mem_append_right _ (List.mem_singleton.mpr hnext.symm)
  have hmp2 : 2 < m := hp.two_le.trans_lt hpm
  have hfac : (m*p).minFac = p := by
    have hprod' : 1 < m*p := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by omega))
    have hprime := Nat.minFac_prime hprod'.ne'
    have hle := Nat.minFac_le_of_dvd hp.one_lt (dvd_mul_left p m)
    rcases hprime.dvd_mul.mp (Nat.minFac_dvd (m*p)) with h | h
    · have := ((Nat.dvd_prime hmp).mp h).resolve_left hprime.ne_one
      omega
    · exact ((Nat.dvd_prime hp).mp h).resolve_left hprime.ne_one
  have hpred : m*p-2*p = (m-2)*p := (Nat.sub_mul m 2 p).symm
  have hsmall : m*p-2*p ∉ terms (n+2) := by
    rw [hpred]
    apply hmin (m-2) (by omega) _ (by omega)
    obtain ⟨u, hu⟩ := hom
    exact ⟨u-1, by omega⟩
  have hx : (terms (n+1)).getLastD 0 = m*p := by simpa only [terms, List.getLastD_concat] using hn
  have hsize : 2*(m*p).minFac < m*p := by
    rw [hfac]
    exact Nat.mul_lt_mul_of_pos_right hmp2 hp.pos
  have hfree : m*p-2*(m*p).minFac ∉ terms (n+1) := by
    rw [hfac]
    exact fun h => hsmall (mem_history_mono (Nat.le_succ (n+1)) h)
  have hcases := minFac_next_cases hx (hom.mul hop) hsize hfree
  rw [hfac] at hcases
  refine ⟨hmp, hpm, hcases.resolve_left (fun h => hsmall ?_)⟩
  exact List.mem_append_right _ (List.mem_singleton.mpr h.symm)

private theorem preceding_multiple_step_bounds {n p m : ℕ} (hp : 1 < p) (hm : 2 < m)
    (hx : (terms n).getLastD 0 = m*p) (hf : (m-2)*p ∉ terms n) :
    (m-2)*p ≤ next (terms n) ∧ next (terms n) ∈ below (terms n) := by
  have hpos : 0 < (m-2)*p := Nat.mul_pos (by omega) (by omega)
  have hcan : (m-2)*p ∈ below (terms n) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨Nat.mul_lt_mul_of_pos_right (by omega) (by omega), hpos, hf,
      hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
        (Nat.dvd_gcd (dvd_mul_left p _) (dvd_mul_left p _)))⟩
  rw [next, if_pos ⟨_, hcan⟩]
  exact ⟨Finset.le_sup (f := id) hcan, by
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨_, hcan⟩⟩

/-- When the preceding odd multiple is still unused, the next term, if it is
    another odd multiple of the same number, is precisely that predecessor. -/
theorem next_odd_multiple_eq_predecessor {n p m : ℕ} (hp : 1 < p)
    (hom : Odd m) (hm : 1 < m) (hx : (terms n).getLastD 0 = m*p)
    (hf : (m-2)*p ∉ terms n) (hodd : Odd (next (terms n))) (hd : p ∣ next (terms n)) :
    next (terms n) = (m-2)*p := by
  obtain ⟨u, hu⟩ := hom
  obtain ⟨hlo, hcan⟩ := preceding_multiple_step_bounds hp (by omega) hx hf
  have hlt : next (terms n) < m*p := hx ▸ Finset.mem_range.mp (Finset.mem_filter.mp hcan).1
  obtain ⟨j, hj⟩ := hd
  have heq := hj.trans (Nat.mul_comm p j)
  obtain ⟨v, hv⟩ := hodd.of_dvd_nat (heq ▸ dvd_mul_right j p)
  have hjlt : j < m := Nat.lt_of_mul_lt_mul_right (heq ▸ hlt)
  apply le_antisymm _ hlo
  exact heq ▸ Nat.mul_le_mul_right p (show j ≤ m-2 by omega)

private theorem least_odd_multiple_descent {n p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hom : Odd m) (hm : 1 < m) (hn : next (terms n) = m*p)
    (hd : m*p < (terms n).getLastD 0)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+2)) :
    ∃ r, r.Prime ∧ r < p ∧ r ∣ m ∧ Odd (next (terms (n+1))) ∧
      (m-2)*p < next (terms (n+1)) ∧ next (terms (n+1)) < m*p ∧
      ¬p ∣ next (terms (n+1)) ∧ r ∣ next (terms (n+1)) := by
  let z := (m-2)*p
  let y := next (terms (n+1))
  have hx : (terms (n+1)).getLastD 0 = m*p := by
    simpa only [terms, List.getLastD_concat] using hn
  have hxo := hom.mul hop
  obtain ⟨u, hu⟩ := hom
  have hzmiss := hmin (m-2) (by omega) (show Odd (m-2) from ⟨u-1, by omega⟩) (by omega)
  have hsum : z + 2*p = m*p := by
    change (m-2)*p+2*p = m*p
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ m)]
  have hpx : p ∣ m*p := dvd_mul_left p _
  obtain ⟨hlo, hyb⟩ := preceding_multiple_step_bounds hp.one_lt (by omega) hx
    (fun h => hzmiss (mem_history_mono (Nat.le_succ (n+1)) h))
  change z ≤ y at hlo
  simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hyb
  obtain ⟨hylt, hypos, hyfresh, hyg⟩ := hyb
  change y < m*p at hylt
  have hzy : z < y := lt_of_le_of_ne hlo fun he =>
    hzmiss (List.mem_append_right _ (List.mem_singleton.mpr he))
  obtain ⟨e, he, heven, _, habove⟩ := even_witness_before_odd hn hxo
    (by have := hp.pos; have := Nat.le_mul_of_pos_right m hp.pos; omega)
  have hyo : Odd y := Nat.not_even_iff_odd.mp fun h => hyfresh
    (even_prefix_at_odd (hx ▸ hxo) (mem_history_mono (Nat.le_succ n) he) heven h hypos
      (hylt.trans (habove hd)).le)
  have small {r : ℕ} (hro : Odd r) (hry : r ∣ y) (hrx : r ∣ m*p) : r < p := by
    obtain ⟨a, ha⟩ := hxo
    obtain ⟨b, hb⟩ := hyo
    have hdif : 2*r ∣ m*p-y := hro.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd
      (by omega) (Nat.dvd_sub hrx hry)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hylt) hdif
    omega
  have hnpy : ¬p ∣ y := fun h => (Nat.lt_irrefl p) (small hop h hpx)
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hyg.ne'
  have hry := hrg.trans (Nat.gcd_dvd_left _ _)
  have hrx := hrg.trans (Nat.gcd_dvd_right _ _)
  have hrlt := small (hyo.of_dvd_nat hry) hry hrx
  have hrm := (hr.dvd_mul.mp hrx).resolve_right fun h =>
    hrlt.ne (((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one)
  exact ⟨r, hr, hrlt, hrm, hyo, hzy, hylt, hnpy, hry⟩

private theorem least_odd_multiple_ascent_source {n p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hom : Odd m) (hm : 1 < m) (hn : next (terms n) = m*p)
    (hu : (terms n).getLastD 0 < m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+2)) :
    (terms n).getLastD 0 = m := by
  let z := (terms n).getLastD 0
  change z < m*p at hu
  obtain ⟨hmp, hpm, _, hrecord⟩ := least_odd_multiple_ascent hp hop hom hm hn hu hmin
  have hup : z < next (terms n) := hn ▸ hu
  have hpos := hp.pos
  have hzpos : 2 ≤ z := (history_wellformed n).1
  have hprod := Nat.mul_pos (show 0 < m by omega) hp.pos
  have small {r : ℕ} (hr : 1 < r) (hor : Odd r) (hrm : r < m) (hrz : r ∣ z) : False := by
    have hpos' := Nat.mul_pos (show 0 < r by omega) hp.pos
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left z hpos')
      (Nat.dvd_gcd (dvd_mul_right r p) hrz)
    apply hmin r (by omega) hor hrm
    exact mem_history_mono (show n+1 ≤ n+2 by omega)
      (mem_of_upward_step n _ hpos' (hr.trans_le hg) hup (hn ▸ Nat.mul_le_mul_right p hrm.le))
  have hzo : Odd z := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hsub : m*p-p = (m-1)*p := by simp only [Nat.sub_mul, one_mul]
    have heven : Even (m*p-p) := by
      rw [hsub]
      obtain ⟨w, hw⟩ := hom
      exact (show Even (m-1) from ⟨w, by omega⟩).mul_right _
    have hbig : p < m*p := by simpa using Nat.mul_lt_mul_of_pos_right hm hp.pos
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left z (by omega : 0 < m*p-p))
      (Nat.dvd_gcd heven.two_dvd he.two_dvd)
    have hgc : 1 < (m*p-p).gcd z := by omega
    have hmem := mem_before_upward_step n (m*p-p) (by omega) hgc hup
      (by rw [hn]; omega)
    exact (hrecord _ (mem_history_mono (Nat.le_succ n) hmem) heven).false
  have hg : 1 < (m*p).gcd z :=
    (powpred_direction hn hprod).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : (m*p).gcd z ≠ 1)
  have hrz := hd.trans (Nat.gcd_dvd_right _ _)
  have hrd : r ∣ m := (hr.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left _ _))).resolve_right (by
    intro hrp
    have h := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
    exact small hp.one_lt hop hpm (h ▸ hrz))
  have hrm := ((Nat.dvd_prime hmp).mp hrd).resolve_left hr.ne_one
  obtain ⟨c, hc⟩ := (show m ∣ z from hrm ▸ hrz)
  have hcp : c < p := by
    by_contra! h
    exact hu.not_ge (hc ▸ Nat.mul_le_mul_left m h)
  have hdz : c ∣ z := hc ▸ dvd_mul_left c m
  have hc1 : c = 1 := by
    by_contra h
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    exact small (by omega) (hzo.of_dvd_nat hdz) (hcp.trans hpm) hdz
  change z = m
  simpa [hc1] using hc

private theorem least_odd_multiple_prime_entry {n p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hom : Odd m) (hm : 1 < m) (hprev : next (terms n) = m)
    (hn : next (terms (n+1)) = m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+3)) :
    ∃ b : ℕ, (terms n).getLastD 0 = 2^b*m ∧ 2^b < p := by
  let z := (terms n).getLastD 0
  have hzpos : 2 ≤ z := (history_wellformed n).1
  have hu : (terms (n+1)).getLastD 0 < m*p := by
    simp only [terms, List.getLastD_concat, hprev]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < m by omega)
  obtain ⟨hmpr, hpm, _, _⟩ := least_odd_multiple_ascent hp hop hom hm hn hu hmin
  have hcan := Finset.mem_filter.mp (below_of_next_prime hmpr (history_wellformed n).1 hprev)
  have hmz : m < z := Finset.mem_range.mp hcan.1
  have hd : m ∣ z := prime_divides_of_gcd hmpr (by simpa only [Nat.gcd_comm] using hcan.2.2.2)
  obtain ⟨h, hh⟩ := hd
  have hhi : z < m*p := hn ▸ (prime_exit_above_entry hmpr hprev).1
  have hhp : h < p := by
    by_contra! hge
    exact hhi.not_ge (hh ▸ Nat.mul_le_mul_left m hge)
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh; omega
  have hpow : h = 2^h.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hh0
    intro r hr hrd
    by_contra hne
    have hor := hr.odd_of_ne_two hne
    have hr3 : 3 ≤ r := by have := hr.two_le; omega
    have hrh := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) hrd
    let d := r*p
    have hdpos : 0 < d := Nat.mul_pos hr.pos hp.pos
    have find : ∃ c : ℕ, Odd c ∧ m ≤ d*c ∧ d*c ≤ h*m := by
      by_cases hsm : m ≤ d
      · exact ⟨1, by decide, by simpa using hsm, by
          simpa [d] using Nat.mul_le_mul hrh hpm.le⟩
      · let s := m/d
        have hdown : s*d ≤ m := Nat.div_mul_le_self _ _
        have hup : m < (s+1)*d := (Nat.div_lt_iff_lt_mul hdpos).mp (by omega : m/d < s+1)
        have hco : ∃ c, Odd c ∧ s < c ∧ c ≤ s+2 := by
          rcases Nat.even_or_odd s with ⟨v, hv⟩ | ⟨v, hv⟩
          · exact ⟨2*v+1, ⟨v, rfl⟩, by omega, by omega⟩
          · exact ⟨2*(v+1)+1, ⟨v+1, rfl⟩, by omega, by omega⟩
        obtain ⟨c, hoc, hsc, hcs⟩ := hco
        refine ⟨c, hoc, ?_, ?_⟩
        · calc m ≤ (s+1)*d := hup.le
               _ ≤ c*d := Nat.mul_le_mul_right _ hsc
               _ = d*c := Nat.mul_comm _ _
        · calc d*c = c*d := Nat.mul_comm _ _
               _ ≤ (s+2)*d := Nat.mul_le_mul_right _ hcs
               _ = s*d+2*d := Nat.add_mul _ _ _
               _ ≤ 3*m := by omega
               _ ≤ h*m := Nat.mul_le_mul_right _ (hr3.trans hrh)
    obtain ⟨c, hoc, hlo, htop⟩ := find
    have hmul : r*c*p = d*c := by dsimp [d]; ring
    have hrpos : 0 < r*c := Nat.mul_pos hr.pos (by obtain ⟨t,ht⟩ := hoc; omega)
    have hupper : r*c*p ≤ z := by rw [hmul, hh, Nat.mul_comm m h]; exact htop
    have hsmall : r*c < m := by
      by_contra! hle
      exact (hupper.trans_lt hhi).not_ge (Nat.mul_le_mul_right p hle)
    have hrv : r ∣ r*c*p := (dvd_mul_right r c).trans (dvd_mul_right _ _)
    have hrz : r ∣ z := hh ▸ hrd.trans (dvd_mul_left h m)
    have hvpos := Nat.mul_pos hrpos hp.pos
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left z hvpos) (Nat.dvd_gcd hrv hrz)
    apply hmin (r*c) hrpos (hor.mul hoc) hsmall
    exact mem_history_mono (show n+1 ≤ n+3 by omega) (mem_of_downward_step n _ hvpos
      (hr.one_lt.trans_le hg) (by rw [hprev, hmul]; exact hlo) hupper)
  refine ⟨h.primeFactorsList.length, ?_, hpow ▸ hhp⟩
  change z = _
  rw [hh, ← hpow, Nat.mul_comm]

/-- An even multiple below the square of an odd prime determines exactly which
multiple follows that prime. -/
theorem even_prime_entry_successor {n q h : ℕ} (hq : q.Prime) (hodd : Odd q)
    (he : Even h) (hh : 0 < h) (hsmall : h < q) (hx : (terms n).getLastD 0 = h*q)
    (hn : next (terms n) = q) : next (terms (n+1)) = (h+1)*q := by
  let y := next (terms (n+1))
  have hqcur : (terms (n+1)).getLastD 0 = q := by simpa only [terms, List.getLastD_concat] using hn
  have hlow : h*q < y := hx ▸ (prime_exit_above_entry hq hn).1
  have hqbound : q < (h+1)*q := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < h+1 by omega) hq.pos
  have hne : (h+1)*q ∉ terms (n+1) := by
    intro hmem
    obtain ⟨i, hi, hv⟩ := (mem_history_index hmem).resolve_left (by have := hq.two_le; omega)
    have hin : i ≤ n := by
      by_contra! h
      have heq : i = n+1 := by omega
      rw [heq, hqcur] at hv
      omega
    cases i with
    | zero =>
      change 2 = (h+1)*q at hv
      have := hq.two_le
      omega
    | succ j =>
      have ho : Odd (h+1) := by obtain ⟨v, hv'⟩ := he; exact ⟨v, by omega⟩
      have hstep : next (terms j) = (h+1)*q := by simpa only [terms, List.getLastD_concat] using hv
      have hpast := even_multiple_before_larger_odd_multiple hodd hh he hsmall ho (by omega) hstep
      have hpos := hx ▸ (history_wellformed n).1
      obtain ⟨s, hs, hhq⟩ := (mem_history_index hpast).resolve_left (by omega)
      have hsn := last_injective (hhq.trans hx.symm)
      omega
  have hprod : 0 < (h+1)*q := by omega
  have hqp : q ≤ h*q := by simpa using Nat.mul_le_mul_right q hh
  have hup : (terms (n+1)).getLastD 0 < y := hqcur ▸ hqp.trans_lt hlow
  have hg : 1 < y.gcd q := by
    have := powpred_direction (L := terms (n+1)) (x := y) rfl
      (show 0 < y by have := hq.pos; omega)
    rw [← hqcur]
    exact this.elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  obtain ⟨c, hc⟩ := prime_divides_of_gcd hq hg
  have hhc : h < c := by
    by_contra! hle
    exact hlow.not_ge (by rw [hc, Nat.mul_comm q c]; exact Nat.mul_le_mul_right q hle)
  apply le_antisymm
  · by_contra! hgreater
    have hdiv : q ∣ (h+1)*q := dvd_mul_left _ _
    have hgc : 1 < ((h+1)*q).gcd q := by simpa only [Nat.gcd_eq_right hdiv] using hq.one_lt
    exact hne (mem_before_upward_step (n+1) _ hprod (hqcur ▸ hgc) hup hgreater)
  · change (h+1)*q ≤ y
    rw [hc, Nat.mul_comm q c]
    exact Nat.mul_le_mul_right q hhc

private theorem least_odd_multiple_fermat_entry {n p m : ℕ} (hp : p.Prime) (hop : Odd p)
    (hom : Odd m) (hm : 1 < m) (hprev : next (terms n) = m)
    (hn : next (terms (n+1)) = m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+3)) :
    ∃ b : ℕ, p = 2^b+1 ∧ (terms n).getLastD 0 = (p-1)*m := by
  obtain ⟨b, hx, hb⟩ := least_odd_multiple_prime_entry hp hop hom hm hprev hn hmin
  have hu : (terms (n+1)).getLastD 0 < m*p := by
    simp only [terms, List.getLastD_concat, hprev]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < m by omega)
  obtain ⟨hmpr, hpm, _, _⟩ := least_odd_multiple_ascent hp hop hom hm hn hu hmin
  have hpositive : 0 < 2^b := pow_pos (by decide) _
  have heven : Even (2^b) := by
    cases b with
    | zero =>
      have hm0 : m < (terms n).getLastD 0 := Finset.mem_range.mp
        (Finset.mem_filter.mp (below_of_next_prime hmpr (history_wellformed n).1 hprev)).1
      simp only [pow_zero, one_mul] at hx
      omega
    | succ b => exact ⟨2^b, by rw [pow_succ]; omega⟩
  have hs := even_prime_entry_successor hmpr hom heven hpositive (hb.trans hpm) hx hprev
  rw [hn, Nat.mul_comm m p] at hs
  have hp' : p = 2^b+1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hs
  exact ⟨b, hp', by simpa only [hp', Nat.add_sub_cancel] using hx⟩

private theorem least_odd_multiple_ascent_history {n p m : ℕ} (hp : p.Prime)
    (hop : Odd p) (hom : Odd m) (hm : 1 < m) (hn : next (terms n) = m*p)
    (hu : (terms n).getLastD 0 < m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+2)) :
    m.Prime ∧ p < m ∧ ∃ b t : ℕ, p = Nat.fermatNumber b ∧ n = t+1 ∧
      (terms t).getLastD 0 = (p-1)*m ∧ next (terms t) = m ∧
      next (terms (n+1)) = (m-1)*p ∧ ∀ v ∈ terms (n+1), Even v → v < (m-1)*p := by
  obtain ⟨hpr, hpm, hnext, hrecord⟩ := least_odd_multiple_ascent hp hop hom hm hn hu hmin
  have hsource := least_odd_multiple_ascent_source hp hop hom hm hn hu hmin
  have heq : m*p-p = (m-1)*p := by simp only [Nat.sub_mul, one_mul]
  rw [heq] at hnext hrecord
  cases n with
  | zero => change 2 = m at hsource; have := hp.two_le; omega
  | succ t =>
    have hprev : next (terms t) = m := by simpa only [terms, List.getLastD_concat] using hsource
    obtain ⟨b, hb, he⟩ := least_odd_multiple_fermat_entry hp hop hom hm hprev hn hmin
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hb
      exact (by decide : ¬Odd (2 : ℕ)) (hb ▸ hop)
    obtain ⟨u, hu⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) hb0 (hb ▸ hp)
    exact ⟨hpr, hpm, u, t, by simpa only [Nat.fermatNumber, ← hu] using hb,
      rfl, he, hprev, hnext, hrecord⟩

/-- At a new numerical minimum among the odd multiples of p seen so far, the
next term is exactly the previous odd multiple, except on a descent through
a smaller prime or on the indicated entry involving a Fermat prime. -/
theorem next_at_new_least_odd_prime_multiple {n p m : ℕ} (hp : p.Prime)
    (hop : Odd p) (hom : Odd m) (hm : 1 < m) (hn : next (terms n) = m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+1)) :
    next (terms (n+1)) = (m-2)*p ∨
      (m*p < (terms n).getLastD 0 ∧ ∃ r : ℕ, r.Prime ∧ r < p ∧ r ∣ m ∧
        Odd (next (terms (n+1))) ∧ (m-2)*p < next (terms (n+1)) ∧
        next (terms (n+1)) < m*p ∧ ¬p ∣ next (terms (n+1)) ∧ r ∣ next (terms (n+1))) ∨
      (m.Prime ∧ p < m ∧ ∃ b t : ℕ, p = Nat.fermatNumber b ∧ n = t+1 ∧
        (terms t).getLastD 0 = (p-1)*m ∧ next (terms t) = m ∧
        next (terms (n+1)) = (m-1)*p ∧ ∀ v ∈ terms (n+1), Even v → v < (m-1)*p) := by
  by_cases heq : next (terms (n+1)) = (m-2)*p
  · exact .inl heq
  right
  have hx : (terms (n+1)).getLastD 0 = m*p := by simpa only [terms, List.getLastD_concat] using hn
  have hfree : (m-2)*p ∉ terms (n+1) := by
    obtain ⟨w, hw⟩ := hom
    exact hmin _ (by omega) ⟨w-1, by omega⟩ (by omega)
  have hlocal (j : ℕ) (hj : 0 < j) (hjo : Odd j) (hjm : j < m) : j*p ∉ terms (n+2) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hmin j hj hjo hjm h
    · have hy := List.mem_singleton.mp h
      exact heq (next_odd_multiple_eq_predecessor hp.one_lt hom hm hx hfree
        (hy ▸ hjo.mul hop) (hy ▸ dvd_mul_left p j))
  rcases powpred_direction hn (Nat.mul_pos (by omega) hp.pos) with hd | ⟨hu, _⟩
  · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
    exact .inl ⟨hlt, least_odd_multiple_descent hp hop hom hm hn hlt hlocal⟩
  · exact .inr (least_odd_multiple_ascent_history hp hop hom hm hn hu hlocal)

/-- After an upward entry at a new least odd multiple of a non-Fermat prime,
the next term is the immediately smaller odd multiple of that prime. -/
theorem next_after_ascent_at_new_least_odd_multiple {n p m : ℕ} (hp : p.Prime)
    (hop : Odd p) (hf : ∀ b : ℕ, p ≠ Nat.fermatNumber b) (hom : Odd m) (hm : 1 < m)
    (hn : next (terms n) = m*p) (hu : (terms n).getLastD 0 < m*p)
    (hmin : ∀ j : ℕ, 0 < j → Odd j → j < m → j*p ∉ terms (n+1)) :
    next (terms (n+1)) = (m-2)*p := by
  rcases next_at_new_least_odd_prime_multiple hp hop hom hm hn hmin with h | ⟨hd, _⟩ | h
  · exact h
  · exact (hu.not_gt hd).elim
  · obtain ⟨_, _, b, _, hb, _⟩ := h
    exact (hf b hb).elim

/-- If p is missing, its numerically least occurring odd multiple either exits
on a short odd descent sharing a smaller prime, or is reached from a larger
prime after an even entry. The latter alternative forces p to be one more
than a power of two. -/
theorem least_odd_multiple_of_missing_prime {p : ℕ} (hp : p.Prime) (hop : Odd p)
    (hmiss : ¬ ∃ t, 1 ≤ t ∧ a t = p) :
    ∃ m : ℕ, 1 < m ∧ Odd m ∧ (∃ t, 1 ≤ t ∧ a t = m*p) ∧
      (∀ j : ℕ, 0 < j → Odd j → j < m → ¬ ∃ t, 1 ≤ t ∧ a t = j*p) ∧
      ((∃ n r : ℕ, next (terms n) = m*p ∧ m*p < (terms n).getLastD 0 ∧
        r.Prime ∧ r < p ∧ r ∣ m ∧ Odd (next (terms (n+1))) ∧
        (m-2)*p < next (terms (n+1)) ∧ next (terms (n+1)) < m*p ∧
        ¬ p ∣ next (terms (n+1)) ∧ r ∣ next (terms (n+1))) ∨
       (m.Prime ∧ p < m ∧ ∃ b n : ℕ, p = Nat.fermatNumber b ∧ (terms n).getLastD 0 = (p-1)*m ∧
         next (terms n) = m ∧ next (terms (n+1)) = m*p ∧
         next (terms (n+2)) = (m-1)*p ∧ ∀ v ∈ terms (n+2), Even v → v < (m-1)*p)) := by
  classical
  obtain ⟨i, hi, _, ho, hdiv⟩ := odd_multiples_unbounded p 0 hop
  have hex : ∃ m : ℕ, Odd m ∧ ∃ t, 1 ≤ t ∧ a t = m*p := by
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨m, ho.of_dvd_nat (hm ▸ dvd_mul_left m p), i, hi, ?_⟩
    simpa only [Nat.mul_comm m p] using hm
  let m := Nat.find hex
  obtain ⟨hom, hocc⟩ := Nat.find_spec hex
  change Odd m at hom
  change ∃ t, 1 ≤ t ∧ a t = m*p at hocc
  have hmin (j : ℕ) (_hj : 0 < j) (hoj : Odd j) (hlt : j < m) :
      ¬ ∃ t, 1 ≤ t ∧ a t = j*p := fun h => Nat.find_min hex hlt ⟨hoj, h⟩
  have hlocal (N j : ℕ) (hj : 0 < j) (hoj : Odd j) (hlt : j < m) :
      j*p ∉ terms N := fun h => hmin j hj hoj hlt (occurs_of_mem h)
  have hm : 1 < m := by
    by_contra! hle
    have he : m = 1 := by obtain ⟨v, hv⟩ := hom; omega
    exact hmiss (by simpa only [he, one_mul] using hocc)
  refine ⟨m, hm, hom, hocc, hmin, ?_⟩
  have hgt : 2 < m*p := by
    have h := Nat.mul_le_mul_right p (show 2 ≤ m by omega)
    have := hp.two_le
    omega
  obtain ⟨j, hj⟩ := index_of_occurrence (by omega : 1 < m*p) hocc
  cases j with
  | zero => change 2 = m*p at hj; omega
  | succ n =>
    have hn : next (terms n) = m*p := by simpa only [terms, List.getLastD_concat] using hj
    rcases next_at_new_least_odd_prime_multiple hp hop hom hm hn (hlocal _) with h | ⟨hd, r, hr⟩ | h
    · obtain ⟨u, hu⟩ := hom
      exact (hlocal (n+2) (m-2) (by omega) ⟨u-1, by omega⟩ (by omega)
        (List.mem_append_right _ (List.mem_singleton.mpr h.symm))).elim
    · exact .inl ⟨n, r, hn, hd, hr⟩
    · obtain ⟨hpr, hpm, b, t, hb, rfl, he, hprev, hnext, hrecord⟩ := h
      exact .inr ⟨hpr, hpm, b, t, hb, he, hprev, hn, hnext, hrecord⟩

/-- A visit to r^e*p before the odd prime p accounts for the preceding odd
    multiple of r at the latest on the immediately following step. -/
theorem prime_power_row_predecessor_before_prime {n r p e : ℕ}
    (hr : r.Prime) (hp : p.Prime) (hor : Odd r) (hop : Odd p) (hrp : r ≤ p) (he : 0 < e)
    (hn : next (terms n) = r^e*p) (hf : p ∉ terms n) :
    r^e*p-2*r ∈ terms n ∨ next (terms (n+1)) = r^e*p-2*r := by
  let x := r^e*p
  have hp3 : 2 < p := by obtain ⟨v, hv⟩ := hop; have := hp.two_le; omega
  have hre : r ≤ r^e := by simpa using Nat.pow_le_pow_right hr.pos (show 1 ≤ e from he)
  have hrx : r ∣ x := dvd_mul_of_dvd_left (dvd_pow_self r he.ne') p
  have hsize : 2*r < x := (Nat.mul_lt_mul_of_pos_right hp3 hr.pos).trans_le
    (by simpa only [x, Nat.mul_comm p r] using Nat.mul_le_mul_right p hre)
  have hplt : p < x := by simpa [x] using Nat.mul_lt_mul_of_pos_right (hr.one_lt.trans_le hre) hp.pos
  have hd : r ∣ x-2*r := Nat.dvd_sub hrx (dvd_mul_left r 2)
  have hodd : Odd x := hor.pow.mul hop
  have hmin : x.minFac = r := by
    have hpr := Nat.minFac_prime (show x ≠ 1 by omega)
    have hle := Nat.minFac_le_of_dvd hr.one_lt hrx
    rcases hpr.dvd_mul.mp (Nat.minFac_dvd x) with h | h
    · exact ((Nat.dvd_prime hr).mp (hpr.dvd_of_dvd_pow h)).resolve_left hpr.ne_one
    · have := ((Nat.dvd_prime hp).mp h).resolve_left hpr.ne_one
      omega
  change next (terms n) = x at hn
  change x-2*r ∈ terms n ∨ next (terms (n+1)) = x-2*r
  by_cases hpred : x-2*r ∈ terms n
  · exact .inl hpred
  have hpos := hr.pos
  have hcur : (terms (n+1)).getLastD 0 = x := by simpa only [terms, List.getLastD_concat] using hn
  rcases powpred_direction hn (by omega) with hdown | ⟨hup, hg⟩
  · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
    obtain ⟨v, hm, hev, _, hb⟩ := even_witness_before_odd hn hodd (by omega)
    have hfr : x-2*r ∉ terms (n+1) := by
      intro hf'
      rcases List.mem_append.mp hf' with h | h
      · exact hpred h
      · have := (List.mem_singleton.mp h).trans hn
        omega
    have heq := next_odd_minFac_pred hcur hodd (hmin ▸ hsize)
      (fun k hk hkx _ hke => even_prefix_at_odd (hcur ▸ hodd)
        (mem_history_mono (Nat.le_succ n) hm) hev hke hk (hkx.trans (hb hlt)).le) (hmin ▸ hfr)
    rw [hmin] at heq
    exact .inr heq
  · obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hqs := hdiv.trans (Nat.gcd_dvd_right _ _)
    have hs : r ∣ (terms n).getLastD 0 := by
      rcases hq.dvd_mul.mp (hdiv.trans (Nat.gcd_dvd_left _ _)) with h | h
      · exact (((Nat.dvd_prime hr).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one) ▸ hqs
      · have hdq : p ∣ (terms n).getLastD 0 := (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one) ▸ hqs
        exact (hf (mem_before_upward_step n p hp.pos (by simpa only [Nat.gcd_eq_left hdq] using hp.one_lt)
          (hn ▸ hup) (hn ▸ hplt))).elim
    exact .inl (mem_before_upward_step n _ (by omega) (hr.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (show 0 < x-2*r by omega)) (Nat.dvd_gcd hd hs)))
      (hn ▸ hup) (hn ▸ by omega))

/-- Visits to both the triple and the quintuple before p is reached force
    both corresponding multiples of p-2 by one step after the later visit. -/
theorem triple_quintuple_predecessors_before_prime {n m p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hthree : next (terms n) = 3*p) (hfive : next (terms m) = 5*p)
    (hf : p ∉ terms (max n m)) :
    3*(p-2) ∈ terms (max n m+2) ∧ 5*(p-2) ∈ terms (max n m+2) := by
  have lift {r i : ℕ} (hr : r.Prime) (hor : Odd r) (hrp : r ≤ p) (hidx : i ≤ max n m)
      (hi : next (terms i) = r*p) : r*(p-2) ∈ terms (max n m+2) := by
    have hgap : r*(p-2) = r*p-2*r := by rw [Nat.mul_sub, Nat.mul_comm r 2]
    have hpre := prime_power_row_predecessor_before_prime hr hp hor (hp.odd_of_ne_two (by omega)) hrp
      (by decide : 0 < 1) (by simpa only [pow_one] using hi) (fun h => hf (mem_history_mono hidx h))
    rw [pow_one, ← hgap] at hpre
    rcases hpre with h | h
    · exact mem_history_mono (by omega) h
    · exact mem_history_mono (m := i+2) (by omega) (List.mem_append_right _ (List.mem_singleton.mpr h.symm))
  exact ⟨lift Nat.prime_three (by decide) (by omega) (Nat.le_max_left _ _) hthree,
    lift (by decide : Nat.Prime 5) (by decide) h5 (Nat.le_max_right _ _) hfive⟩

/-- Before a descent from h*q to a prime q, each smaller odd prime-power
    coefficient s^e with s < q has already forced s^e*q - 2*s. -/
theorem prime_power_predecessor_before_prime_entry {n h q s e : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hos : Odd s) (hsq : s < q) (he : 0 < e)
    (hcoef : s^e < h) (hx : (terms n).getLastD 0 = h*q) (hn : next (terms n) = q) :
    s^e*q - 2*s ∈ terms n := by
  let x := s^e*q
  have hsq2 := hs.two_le.trans_lt hsq
  have hsp : s ≤ s^e := by simpa using Nat.pow_le_pow_right hs.pos (show 1 ≤ e from he)
  have hxq : q < x := by
    simpa only [one_mul, x] using Nat.mul_lt_mul_of_pos_right (hs.one_lt.trans_le hsp) hq.pos
  have hparent : x < h*q := Nat.mul_lt_mul_of_pos_right hcoef hq.pos
  have hqx : q ∣ x := dvd_mul_left q _
  have hgc := hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (h*q) (by omega : 0 < x))
    (Nat.dvd_gcd hqx (dvd_mul_left q h)))
  have hxm := mem_of_downward_step n x (by omega) (hx ▸ hgc) (hn ▸ hxq.le) (hx ▸ hparent.le)
  have hseen : x ∈ terms n := (List.mem_append.mp hxm).resolve_right
    (fun h => hxq.ne' ((List.mem_singleton.mp h).trans hn))
  obtain ⟨j, hjn, hj⟩ := (mem_history_index hseen).resolve_left (by omega)
  have hlt : j < n := lt_of_le_of_ne hjn fun heq => hparent.ne ((heq ▸ hj).symm.trans hx)
  cases j with
  | zero => change 2 = x at hj; omega
  | succ i =>
    have hi : next (terms i) = x := by simpa only [terms, List.getLastD_concat] using hj
    have hf : q ∉ terms i := fun h => (hn ▸ (next_fresh (history_wellformed n).1).2)
      (mem_history_mono (by omega : i ≤ n) h)
    rcases prime_power_row_predecessor_before_prime hs hq hos (hq.odd_of_ne_two (by omega))
      hsq.le he hi hf with h | h
    · exact mem_history_mono (by omega) h
    · exact mem_history_mono (m := i+2) (by omega) (List.mem_append_right _ (List.mem_singleton.mpr h.symm))

/-- From an odd multiple of the prime d, with the smaller even candidates used,
reach the target z or leave the multiples of d within t steps. The first departure
has odd endpoints separated by at least twice their common prime q distinct from d. -/
theorem odd_prime_multiple_descent_window {d z : ℕ} (hd : d.Prime) (hoz : Odd z) (hdz : d ∣ z) (t n : ℕ)
    (hx : (terms n).getLastD 0 = z+(2*t)*d)
    (hev : ∀ v : ℕ, 0 < v → Even v → v+3 ≤ z+(2*t)*d → v ∈ terms n) :
    z ∈ terms (n+t) ∨
      ∃ i q : ℕ, n ≤ i ∧ i < n+t ∧ q.Prime ∧ Odd q ∧ q ≠ d ∧
        d ∣ (terms i).getLastD 0 ∧ Odd ((terms i).getLastD 0) ∧
        (terms i).getLastD 0 ≤ z+(2*t)*d ∧ Odd (next (terms i)) ∧
        ¬d ∣ next (terms i) ∧ z < next (terms i) ∧
        next (terms i)+2*q ≤ (terms i).getLastD 0 ∧
        q ∣ (terms i).getLastD 0 ∧ q ∣ next (terms i) ∧
        ∀ l, n ≤ l → l < i → Odd ((terms l).getLastD 0) ∧
          d ∣ (terms l).getLastD 0 ∧ next (terms l)+2*d ≤ (terms l).getLastD 0 := by
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases hm : z ∈ terms (n+t)
    · exact .inl hm
    right
    have hzpos : 0 < z := by obtain ⟨u, hu⟩ := hoz; omega
    have ht : 0 < t := by
      by_contra! ht
      have hmem : z+(2*t)*d ∈ terms n := hx ▸ last_mem_history n
      exact hm (by simpa [show t = 0 by omega] using hmem)
    have htd : 0 < (2*t)*d := Nat.mul_pos (by omega) hd.pos
    let x := (terms n).getLastD 0
    let y := next (terms n)
    have hxv : x = z+(2*t)*d := hx
    have hxo : Odd x := hxv ▸ hoz.add_even (show Even ((2*t)*d) from ⟨t*d, by ring⟩)
    have hdx : d ∣ x := hxv ▸ dvd_add hdz (dvd_mul_left d _)
    have hc : z ∈ below (terms n) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hzpos, fun h => hm (mem_history_mono (by omega) h),
        hd.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hzpos)
          (Nat.dvd_gcd hdz hdx))⟩
    have hsup : y = (below (terms n)).sup id := by
      simp only [y, next, if_pos (show (below (terms n)).Nonempty from ⟨_, hc⟩)]
    have hym : y ∈ below (terms n) := hsup ▸ (by
      simpa using Finset.sup_mem_of_nonempty (f := id) ⟨_, hc⟩)
    obtain ⟨hyr, hyp, hyfree, hyg⟩ := Finset.mem_filter.mp hym
    have hyx : y < x := Finset.mem_range.mp hyr
    have hyz : z ≤ y := hsup ▸ Finset.le_sup (f := id) hc
    have hycur : (terms (n+1)).getLastD 0 = y := by simp only [terms, List.getLastD_concat, y]
    have hzlt : z < y := lt_of_le_of_ne hyz fun he => hm (mem_history_mono (m := n+1)
      (by omega) (he ▸ hycur ▸ last_mem_history (n+1)))
    change 1 < y.gcd x at hyg
    have hyo : Odd y := Nat.not_even_iff_odd.mp fun he => by
      have hne : x ≠ y+1 := by
        intro heq
        rw [heq, Nat.gcd_self_add_right, Nat.gcd_one_right] at hyg
        omega
      obtain ⟨a, ha⟩ := hxo
      obtain ⟨b, hb⟩ := he
      exact hyfree (hev y hyp ⟨b, hb⟩ (by omega))
    by_cases hdy : d ∣ y
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, y = z+(2*s)*d := by
        obtain ⟨u, hu⟩ := hdy
        obtain ⟨v, hv⟩ := hdz
        have hvu := Nat.le_of_mul_le_mul_left (show d*v ≤ d*u by rwa [← hv, ← hu]) hd.pos
        obtain ⟨a, ha⟩ := hyo.of_dvd_nat (hu ▸ dvd_mul_left u d)
        obtain ⟨b, hb⟩ := hoz.of_dvd_nat (hv ▸ dvd_mul_left v d)
        let s := (u-v)/2
        have hcoef : u = v+2*s := by dsimp [s]; omega
        exact ⟨s, by rw [hu, hcoef, Nat.mul_add, ← hv, Nat.mul_comm d]⟩
      have hst : s < t := by
        have := Nat.lt_of_mul_lt_mul_right (show (2*s)*d < (2*t)*d by omega)
        omega
      rcases ih s hst (n+1) (hycur.trans hs)
        (fun v hv he hl => mem_history_mono (Nat.le_succ n) (hev v hv he (by omega))) with
        h | ⟨i, q, hi, ht', hq, hqo, hne, hdr, ho, hb, hv, hnd, hzy, hgap, hqu, hqv, path⟩
      · exact (hm (mem_history_mono (by omega) h)).elim
      · refine ⟨i, q, by omega, by omega, hq, hqo, hne, hdr, ho, by omega, hv, hnd,
          hzy, hgap, hqu, hqv, ?_⟩
        intro l hnl hli
        rcases hnl.eq_or_lt with rfl | hlt
        · have hbnd := Nat.mul_le_mul_right d (by omega : 2*s+2 ≤ 2*t)
          rw [Nat.add_mul] at hbnd
          exact ⟨hxo, hdx, show y+2*d ≤ x by omega⟩
        · exact path l hlt hli
    · obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hyg.ne'
      have hqx := hdiv.trans (Nat.gcd_dvd_right _ _)
      have hqy := hdiv.trans (Nat.gcd_dvd_left _ _)
      have hqo := hyo.of_dvd_nat hqy
      have hqd : q ≠ d := fun h => hdy (h ▸ hqy)
      have hd := Nat.dvd_sub hqx hqy
      have hge := Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) hd
      have hne : x-y ≠ q := by
        obtain ⟨a, ha⟩ := hxo
        obtain ⟨b, hb⟩ := hyo
        obtain ⟨c, hc⟩ := hqo
        omega
      have hge' := Nat.le_of_dvd (by omega : 0 < x-y-q) (Nat.dvd_sub hd (dvd_refl q))
      exact ⟨n, q, le_rfl, by omega, hq, hqo, hqd, hdx, hxo, hxv.le, hyo,
        hdy, hzlt, by omega, hqx, hqy, fun _ hl hlt => (hlt.not_ge hl).elim⟩

private theorem mem_before_decreasing_run {m i w : ℕ} (hi : m ≤ i) (hw : w ∈ terms i)
    (hlt : w < (terms i).getLastD 0)
    (hpath : ∀ l, m ≤ l → l < i → next (terms l) < (terms l).getLastD 0) :
    w ∈ terms m := by
  induction i, hi using Nat.le_induction with
  | base => exact hw
  | succ i hi ih =>
    have hcur : (terms (i+1)).getLastD 0 = next (terms i) := by simp [terms]
    rcases List.mem_append.mp hw with hold | hnew
    · exact ih hold ((hcur ▸ hlt).trans (hpath i hi (Nat.lt_succ_self _)))
        (fun l hm hl => hpath l hm (by omega))
    · exact (hlt.ne ((List.mem_singleton.mp hnew).trans hcur.symm)).elim

/-- After a descending entry, certify z using just the history before entry. An
odd competitor v off the d-row cannot take priority over a still unused multiple
of d strictly between v and the current row value. -/
theorem odd_target_by_descent_of_covered_exits {n t d z : ℕ}
    (hd : d.Prime) (hoz : Odd z) (hdz : d ∣ z)
    (hn : next (terms n) = z+(2*t)*d) (hdown : z+(2*t)*d < (terms n).getLastD 0)
    (hused : ∀ j q v : ℕ, Odd j → j*d ≤ z+(2*t)*d → q.Prime → q ≠ d →
      q ∣ j → Odd v → ¬d ∣ v → z < v → v+2*q ≤ j*d → q ∣ v →
      j*d ∈ terms n ∨ v ∈ terms n ∨
        ∃ w : ℕ, v < w ∧ w < j*d ∧ d ∣ w ∧ w ∉ terms n) :
    z ∈ terms (n+1+t) := by
  let b := z+(2*t)*d
  have hbo : Odd b := hoz.add_even (show Even ((2*t)*d) from ⟨t*d, by ring⟩)
  have hbpos : 1 < b := by
    have hzpos : 0 < z := by obtain ⟨u, hu⟩ := hoz; omega
    have := hd.one_lt.trans_le (Nat.le_of_dvd hzpos hdz)
    dsimp [b]; omega
  have hx : (terms (n+1)).getLastD 0 = b := by simpa only [terms, List.getLastD_concat] using hn
  obtain ⟨e, hem, he, _, hhigh⟩ := even_witness_before_odd hn hbo hbpos
  apply (odd_prime_multiple_descent_window hd hoz hdz t (n+1) hx
    (fun k hk hke hlt => even_prefix_at_odd (hx ▸ hbo) (mem_history_mono (Nat.le_succ n) hem)
      he hke hk (by have := hhigh hdown; dsimp [b] at *; omega))).resolve_right
  rintro ⟨i, q, hi, _, hq, _, hne, ⟨j, hj⟩, hodd, hbound, hvo, hnd, hzv, hgap, hqu, hqv, path⟩
  have heq := hj.trans (Nat.mul_comm d j)
  have hqj := (hq.dvd_mul.mp (heq ▸ hqu)).resolve_right fun h =>
    hne (((Nat.dvd_prime hd).mp h).resolve_left hq.ne_one)
  rcases hused j q _ (hodd.of_dvd_nat (heq ▸ dvd_mul_right j d)) (heq ▸ hbound)
    hq hne hqj hvo hnd hzv (heq ▸ hgap) hqv with h | h | ⟨w, hvw, hwu, hdw, hfree⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hlast : next (terms l) = j*d := by simpa only [terms, List.getLastD_concat] using heq
    exact (next_fresh (history_wellformed l).1).2
      (hlast.symm ▸ mem_history_mono (by omega : n ≤ l) h)
  · exact (next_fresh (history_wellformed i).1).2 (mem_history_mono (by omega : n ≤ i) h)
  · have hlt : w < (terms i).getLastD 0 := heq.symm ▸ hwu
    have hg := hd.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < w))
      (Nat.dvd_gcd hdw (hj ▸ dvd_mul_right d j)))
    have hm := mem_of_downward_step i w (by omega) hg hvw.le hlt.le
    have hpre : w ∈ terms i := (List.mem_append.mp hm).resolve_right fun h =>
      hvw.ne' (List.mem_singleton.mp h)
    have hold := mem_before_decreasing_run hi hpre hlt fun l hn hl => by
      have := (path l hn hl).2.2
      have := hd.pos
      omega
    rcases List.mem_append.mp hold with h | h
    · exact hfree h
    · have := (List.mem_singleton.mp h).trans hn
      omega

/-- With the even z+9 already used, a visit to z+12 reaches the odd multiple
of three z within two steps unless it immediately exits to z+2 through five. -/
theorem two_steps_from_odd_triple {z n : ℕ} (ho : Odd z) (hd : 3 ∣ z)
    (hx : (terms n).getLastD 0 = z+12) (he : z+9 ∈ terms n) :
    z ∈ terms (n+2) ∨ (5 ∣ z+12 ∧ next (terms n) = z+2 ∧ z+6 ∈ terms n) := by
  have hxo : Odd ((terms n).getLastD 0) := hx ▸ ho.add_even (by decide : Even 12)
  have hev : Even (z+9) := ho.add_odd (by decide)
  rcases odd_prime_multiple_descent_window Nat.prime_three ho hd 2 n (by simpa using hx)
    (fun v hv hvE hl => even_prefix_at_odd hxo he hev hvE hv (by omega)) with
    h | ⟨i, q, hni, htime, hq, hqo, hne, h3, hu, hub, _, _, hzy, hdiff, hqu, hqy, _⟩
  · exact .inl h
  right
  have hq5 : 5 ≤ q := by
    obtain ⟨b, hb⟩ := hqo
    have := hq.two_le
    omega
  have hcur : (terms i).getLastD 0 = z+12 := by
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := ho
    omega
  have hidx : i = n := last_injective (hcur.trans hx.symm)
  subst i
  have hqeq : q = 5 := by omega
  subst q
  have hnext : next (terms n) = z+2 := by omega
  refine ⟨hx ▸ hqu, hnext, ?_⟩
  have hseen := mem_of_downward_step n (z+6) (by omega)
    ((by decide : 1 < 3).trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < z+6)) (Nat.dvd_gcd (by omega : 3 ∣ z+6) h3)))
    (by omega) (by omega)
  rcases List.mem_append.mp hseen with h | h
  · exact h
  · have := List.mem_singleton.mp h
    omega

/-- If the odd triple below 6*t+9 is still missing two steps after visiting it,
the entry used a prime at least seven dividing the cofactor 2*t+3. Its whole
row below 6*t+9, including the cofactor itself, was already in the history. -/
theorem entry_at_skipped_odd_triple {n t : ℕ} (hn : next (terms n) = 6*t+9)
    (hmiss : 6*t+3 ∉ terms (n+3)) :
    (terms n).getLastD 0 < 6*t+9 ∧ Odd ((terms n).getLastD 0) ∧
      next (terms (n+1)) = 6*t+6 ∧ next (terms (n+2)) = 6*t+4 ∧
      ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ 2*t+3 ∧ q ∣ (terms n).getLastD 0 ∧
        ∀ k : ℕ, 0 < k → k < 6*t+9 → q ∣ k → k ∈ terms n := by
  have hx : (terms (n+1)).getLastD 0 = 6*t+9 := by simpa only [terms, List.getLastD_concat] using hn
  have hf {i : ℕ} (hi : i ≤ n+3) : 6*t+3 ∉ terms i := fun h => hmiss (mem_history_mono hi h)
  obtain ⟨hskip, hefree⟩ := (three_next_cases (n+1) t hx (hf (by omega))).resolve_left fun h =>
    hf (i := n+2) (by omega) (List.mem_append_right _ (List.mem_singleton.mpr h.symm))
  have hcur : (terms (n+2)).getLastD 0 = 6*t+6 := by simpa only [terms, List.getLastD_concat] using hskip
  let y := next (terms (n+2))
  have hc : 6*t+3 ∈ below (terms (n+2)) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hcur]
    exact ⟨by omega, by omega, hf (by omega), (by decide : 1 < 3).trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd (by omega : 3 ∣ 6*t+3) (by omega)))⟩
  have hsup : y = (below (terms (n+2))).sup id := by
    simp only [y, next, if_pos (show (below (terms (n+2))).Nonempty from ⟨_, hc⟩)]
  have hlo : 6*t+3 ≤ y := hsup ▸ Finset.le_sup (f := id) hc
  have hy : y ∈ below (terms (n+2)) := hsup ▸ (by
    simpa using Finset.sup_mem_of_nonempty (f := id) ⟨_, hc⟩)
  simp only [below, Finset.mem_filter, Finset.mem_range, hcur] at hy
  obtain ⟨hylt, _, _, hyg⟩ := hy
  have hyne : y ≠ 6*t+3 := fun h => hmiss (List.mem_append_right _ (List.mem_singleton.mpr h.symm))
  have hne1 : y+1 ≠ 6*t+6 := by
    intro he
    rw [← he, Nat.gcd_self_add_right, Nat.gcd_one_right] at hyg
    omega
  have hlast : y = 6*t+4 := by omega
  have hodd : Odd (6*t+9) := ⟨3*t+4, by omega⟩
  obtain ⟨hup, hg⟩ : (terms n).getLastD 0 < 6*t+9 ∧ 1 < (6*t+9).gcd ((terms n).getLastD 0) := by
    rcases powpred_direction hn (by omega) with h | h
    · have hd := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      obtain ⟨e, he, hev, _, hbound⟩ := even_witness_before_odd hn hodd (by omega)
      exact (hefree (even_prefix_at_odd (hx ▸ hodd) (mem_history_mono (Nat.le_succ n) he)
        hev ⟨3*t+3, by omega⟩ (by omega) (by have := hbound hd; omega))).elim
    · exact h
  have used {r k : ℕ} (hr : 1 < r) (hk : 0 < k) (hl : k < 6*t+9)
      (hd : r ∣ k) (hs : r ∣ (terms n).getLastD 0) : k ∈ terms n :=
    mem_before_upward_step n k hk (hr.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hk) (Nat.dvd_gcd hd hs))) (hn ▸ hup) (hn ▸ hl)
  have hso : Odd ((terms n).getLastD 0) := Nat.not_even_iff_odd.mp fun h =>
    hefree (mem_history_mono (Nat.le_succ n)
      (used (by decide : 1 < 2) (by omega) (by omega) (by omega) h.two_dvd))
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hqs := hd.trans (Nat.gcd_dvd_right _ _)
  have hqx := hd.trans (Nat.gcd_dvd_left _ _)
  have hn3 : q ≠ 3 := fun h => hf (i := n) (by omega)
    (used hq.one_lt (by omega) (by omega) (by rw [h]; omega) hqs)
  have hn5 : q ≠ 5 := by
    intro he
    subst q
    have hh : 6*t+4 ∈ terms n := used (by decide : 1 < 5) (by omega) (by omega) (by omega) hqs
    apply (next_fresh (history_wellformed (n+2)).1).2
    rw [show next (terms (n+2)) = 6*t+4 from hlast]
    exact mem_history_mono (by omega : n ≤ n+2) hh
  have hq7 : 7 ≤ q := by
    have := hq.two_le
    obtain ⟨b, hb⟩ := hso.of_dvd_nat hqs
    omega
  have hfactor : q ∣ 2*t+3 := (hq.dvd_mul.mp ((show 6*t+9 = 3*(2*t+3) by omega) ▸ hqx)).resolve_left
    (fun h => hn3 (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hq.ne_one))
  exact ⟨hup, hso, hskip, hlast, q, hq, hq7, hfactor, hqs, fun _ hk hl hd => used hq.one_lt hk hl hd hqs⟩

/-- A descent from 3p to an even value belongs to the consecutive passage
    2p, p, 3p, 3p-3, ending at a new even record. -/
theorem even_descent_after_triple_prime {n p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (ht : next (terms n) = 3*p) (he : Even (next (terms (n+1))))
    (hd : next (terms (n+1)) < 3*p) :
    ∃ i, n = i+1 ∧ (terms i).getLastD 0 = 2*p ∧ next (terms i) = p ∧
      next (terms (n+1)) = 3*p-3 ∧ ∀ v ∈ terms (n+1), Even v → v < 3*p-3 := by
  let y := next (terms (n+1))
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3*p) := (by decide : Odd (3 : ℕ)).mul ho
  have hcur : (terms (n+1)).getLastD 0 = 3*p := by simpa only [terms, List.getLastD_concat] using ht
  have hypos : 2 ≤ y := (next_fresh (history_wellformed (n+1)).1).1
  have hyfree : y ∉ terms (n+1) := (next_fresh (history_wellformed (n+1)).1).2
  have hyg : 1 < y.gcd (3*p) := by
    rw [← hcur]
    exact (powpred_direction (L := terms (n+1)) (x := y) rfl (by omega)).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  change y < 3*p at hd
  have gap {d : ℕ} (h : 3 ≤ d) (hy : d ∣ y) (hx : d ∣ 3*p) : y ≤ 3*p-3 := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) (Nat.dvd_sub hx hy)
    omega
  have hyb := (factor_of_semiprime_gcd (by decide : Nat.Prime 3) hp hyg).elim
    (fun h => gap le_rfl h (dvd_mul_right 3 p)) (fun h => gap h3 h (dvd_mul_left p 3))
  obtain ⟨u, hu⟩ := ho
  have hshape : (terms (n+1)).getLastD 0 = 6*u+3 := by omega
  have hb : 6*u = 3*p-3 := by omega
  have hbe : Even (3*p-3) := ⟨3*u, by omega⟩
  have hbf : 3*p-3 ∉ terms (n+1) := fun h => hyfree
    (even_prefix_at_odd (hcur ▸ hto) h hbe he (by omega) hyb)
  have hnext := (next_odd_triple_even (by omega : 0 < u) hshape (hb ▸ hbf)).trans hb
  have hrecord (v : ℕ) (hv : v ∈ terms (n+1)) (hev : Even v) : v < 3*p-3 := by
    by_contra! h
    exact hbf (even_prefix_at_odd (hcur ▸ hto) hv hev hbe (by omega) h)
  have hup : (terms n).getLastD 0 < 3*p := by
    rcases powpred_direction ht (by omega) with h | h
    · have hl := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      obtain ⟨v, hv, hev, _, hbound⟩ := even_witness_before_odd ht hto (by omega)
      have := hrecord v (mem_history_mono (Nat.le_succ n) hv) hev
      have := hbound hl
      omega
    · exact h.1
  have hsourceG : 1 < ((terms n).getLastD 0).gcd (3*p) := by
    rw [Nat.gcd_comm]
    exact (powpred_direction ht (by omega)).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have hsourceD : p ∣ (terms n).getLastD 0 :=
    (factor_of_semiprime_gcd (by decide : Nat.Prime 3) hp hsourceG).resolve_left fun h => by
      have hg := (by decide : 1 < 3).trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (by omega : 0 < 3*p-3))
        (Nat.dvd_gcd (Nat.dvd_sub (dvd_mul_right 3 p) (dvd_refl 3)) h))
      exact hbf (mem_of_upward_step n (3*p-3) (by omega) hg (ht ▸ hup) (by omega))
  have mult {z : ℕ} (hz : 0 < z) (hlt : z < 3*p) (hdv : p ∣ z) : z = p ∨ z = 2*p := by
    obtain ⟨c, hc⟩ := hdv
    have hsmall : c < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      rw [Nat.mul_comm p 3, ← hc] at this
      omega
    interval_cases c
    · simp at hc; omega
    · exact .inl (by simpa using hc)
    · exact .inr (by simpa only [Nat.mul_comm p 2] using hc)
  have hseen : p ∈ terms n :=
    (prime_at_triple_ascent hp (show Odd p from ⟨u, hu⟩) ht hup).resolve_right
      fun h => (Nat.not_even_iff_odd.mpr (show Odd p from ⟨u, hu⟩)) (h ▸ he)
  have hsource := mult (by have := (history_wellformed n).1; omega) hup hsourceD
  cases n with
  | zero => change 2 = p ∨ 2 = 2*p at hsource; omega
  | succ i =>
    have hparent : next (terms i) = p := by
      have hne : (terms (i+1)).getLastD 0 ≠ 2*p := by
        intro h2
        have ht2 : next (terms i) = 2*p := by simpa only [terms, List.getLastD_concat] using h2
        rcases List.mem_append.mp hseen with h | h
        · exact no_prime_multiple_before_double hp ⟨u, hu⟩ (ht2 ▸ (next_fresh (history_wellformed i).1).2)
            p h (dvd_refl p)
        · have := (List.mem_singleton.mp h).trans ht2
          omega
      simpa only [terms, List.getLastD_concat] using hsource.resolve_right hne
    have hbelow := Finset.mem_filter.mp (below_of_next_prime hp (history_wellformed i).1 hparent)
    have hgreater := Finset.mem_range.mp hbelow.1
    have hdiv := prime_divides_of_gcd hp
      (by simpa only [Nat.gcd_comm] using hbelow.2.2.2 : 1 < ((terms i).getLastD 0).gcd p)
    have hupper : (terms i).getLastD 0 < 3*p := ht ▸ (prime_exit_above_entry hp hparent).1
    exact ⟨i, rfl, (mult (by omega) hupper hdiv).resolve_left hgreater.ne', hparent, hnext, hrecord⟩

/-- Any even successor of 3p certifies that p occurred before 3p. -/
theorem prime_before_even_successor_of_triple {n p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (ht : next (terms n) = 3*p) (he : Even (next (terms (n+1)))) : p ∈ terms n := by
  by_cases hd : next (terms (n+1)) < 3*p
  · obtain ⟨i, rfl, _, hs, _, _⟩ := even_descent_after_triple_prime hp h3 ht he hd
    exact List.mem_append_right _ (List.mem_singleton.mpr hs.symm)
  have hcur : (terms (n+1)).getLastD 0 = 3*p := by simpa only [terms, List.getLastD_concat] using ht
  have hne : next (terms (n+1)) ≠ 3*p := fun h =>
    (next_fresh (history_wellformed (n+1)).1).2 (h ▸ hcur ▸ last_mem_history (n+1))
  have hup : (terms (n+1)).getLastD 0 < next (terms (n+1)) := by omega
  have hg : 1 < p.gcd ((terms (n+1)).getLastD 0) := by
    simpa only [hcur, Nat.gcd_eq_left (dvd_mul_left p 3)] using hp.one_lt
  rcases List.mem_append.mp (mem_before_upward_step (n+1) p hp.pos hg hup (by omega)) with h | h
  · exact h
  · have := (List.mem_singleton.mp h).trans ht
    omega

/-- An unfilled gap below an occurring prime triple forces five consecutive terms. -/
theorem five_terms_of_missing_triple_predecessor {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hocc : ∃ i, 1 ≤ i ∧ a i = 3*p) (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = 3*p-6) :
    ∃ n, (terms n).getLastD 0 = 2*p ∧ next (terms n) = p ∧
      next (terms (n+1)) = 3*p ∧ next (terms (n+2)) = 3*p-3 ∧
      next (terms (n+3)) = 3*p-5 := by
  obtain ⟨j, hj⟩ := index_of_occurrence (by omega : 1 < 3*p) hocc
  cases j with
  | zero => change 2 = 3*p at hj; omega
  | succ i =>
    have hn : next (terms i) = 3*p := by simpa only [terms, List.getLastD_concat] using hj
    obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
    let t := s-1
    have ht : 3*p = 6*t+9 := by dsimp [t]; omega
    have hf : 6*t+3 ∉ terms (i+3) := fun h => hmiss (occurs_of_mem ((show 6*t+3 = 3*p-6 by omega) ▸ h))
    obtain ⟨_, _, hskip, hlast, _⟩ := entry_at_skipped_odd_triple (hn.trans ht) hf
    obtain ⟨n, rfl, hx, hprime, hrecord, _⟩ := even_descent_after_triple_prime hp (by omega) hn
      (hskip ▸ (show Even (6*t+6) from ⟨3*t+3, by omega⟩)) (by omega)
    exact ⟨n, hx, hprime, hn, hrecord, hlast.trans (by omega)⟩

open Classical in
/-- At most eighteen observed prime triples in each doubling interval have
    a permanently missing predecessor among the odd multiples of three. -/
theorem bounded_missing_predecessors_of_prime_triples (t : ℕ) (ht : 4 ≤ t) :
    ((Finset.Icc (2*t) (4*t)).filter (fun p : ℕ => p.Prime ∧
      (∃ i, 1 ≤ i ∧ a i = 3*p) ∧ ¬ ∃ i, 1 ≤ i ∧ a i = 3*p-6)).card ≤ 18 := by
  classical
  apply bounded_even_prime_entries (L := 2) (t := t) ht
  intro p h
  obtain ⟨hI, hp, hocc, hmiss⟩ := Finset.mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
  obtain ⟨n, hx, hn, _⟩ := five_terms_of_missing_triple_predecessor hp (by omega) hocc hmiss
  exact ⟨hp, hp.odd_of_ne_two (by omega), hlo, hhi, n, 2, le_rfl, le_rfl,
    hx ▸ (show Even (2*p) from ⟨p, by omega⟩), hx, hn⟩

private theorem even_mem_before_triple_without_prime {p n v : ℕ} (hp : p.Prime)
    (h3 : 3 ≤ p) (ht : next (terms n) = 3*p) (hf : p ∉ terms (n+2))
    (hv : 0 < v) (he : Even v) (hlt : v < 3*p) : v ∈ terms n := by
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3*p) := (by decide : Odd (3 : ℕ)).mul ho
  have hdown : 3*p < (terms n).getLastD 0 := by
    rcases powpred_direction ht (by omega) with h | ⟨hu, _⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
    rcases prime_at_triple_ascent hp ho ht hu with h | h
    · exact (hf (mem_history_mono (by omega : n ≤ n+2) h)).elim
    · exact (hf (List.mem_append_right _ (List.mem_singleton.mpr h.symm))).elim
  obtain ⟨E, hm, hE, _, hbound⟩ := even_witness_before_odd ht hto (by omega)
  have hcur : (terms (n+1)).getLastD 0 = 3*p := by
    simpa only [terms, List.getLastD_concat] using ht
  have hm' := even_prefix_at_odd (hcur ▸ hto) (mem_history_mono (Nat.le_succ n) hm)
    hE he hv (hlt.trans (hbound hdown)).le
  rcases List.mem_append.mp hm' with h | h
  · exact h
  · exact (hlt.ne ((List.mem_singleton.mp h).trans ht)).elim

private theorem prime_mem_by_triple_of_covered_gap_at_pred {i n p : ℕ} (hp : p.Prime)
    (h3 : 3 ≤ p) (ht : next (terms n) = 3*p)
    (hb : (terms i).getLastD 0 = 3*p-3)
    (hgap : ∀ z, p < z → z < 3*p → Odd z → 3 ∣ z → z ∈ terms i) :
    p ∈ terms (n+2) := by
  by_contra hf
  have ho := hp.odd_of_ne_two (by omega)
  have he : Even (3*p-3) := by obtain ⟨v, hv⟩ := ho; exact ⟨3*v, by omega⟩
  have hm := even_mem_before_triple_without_prime hp h3 ht hf (by omega : 0 < 3*p-3) he (by omega)
  obtain hc | ⟨j, hj, hlast⟩ := mem_history_index hm
  · omega
  have hji : j = i := last_injective (hlast.trans hb.symm)
  have hforced : next (terms (n+1)) = p := by
    apply (prime_next_at_semiprime_iff (by decide : Nat.Prime 3) hp (by decide) ho ht
      (fun h => hf (mem_history_mono (by omega : n ≤ n+2) h)) (.inl h3)).mpr
    intro z hzo hpz hzt hz
    have hd : 3 ∣ z := hz.resolve_left fun hpd => by
      obtain ⟨j, hj⟩ := hpd
      have hjlt : j < 3 := by
        by_contra! hle
        have := Nat.mul_le_mul_left p hle
        rw [Nat.mul_comm p 3, ← hj] at this
        omega
      have hjo : Odd j := hzo.of_dvd_nat (hj ▸ dvd_mul_left j p)
      obtain ⟨w, hw⟩ := hjo
      rw [show j = 1 by omega, Nat.mul_one] at hj
      omega
    exact mem_history_mono (by omega : i ≤ n) (hgap z hpz hzt hzo hd)
  exact hf (List.mem_append_right _ (List.mem_singleton.mpr hforced.symm))

/-- If 3p-3 rises or descends as far as p, the prime has occurred by the
    step after 3p, independently of the relative times of the two edges. -/
theorem prime_mem_by_triple_of_arc_from_pred {i n p : ℕ} (hp : p.Prime)
    (h3 : 3 ≤ p) (ht : next (terms n) = 3*p)
    (hb : (terms i).getLastD 0 = 3*p-3)
    (harc : next (terms i) ≤ p ∨ 3*p-3 < next (terms i)) : p ∈ terms (n+2) := by
  apply prime_mem_by_triple_of_covered_gap_at_pred hp h3 ht hb
  intro z hpz hzt _ hd
  have hdb : 3 ∣ (terms i).getLastD 0 := hb ▸ Nat.dvd_sub (dvd_mul_right 3 p) (dvd_refl 3)
  have hgz := (by decide : 1 < 3).trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (by omega : 0 < z)) (Nat.dvd_gcd hd hdb))
  have hzb : z ≤ 3*p-3 := by obtain ⟨w, hw⟩ := hd; omega
  rcases harc with hlow | hup
  · rcases List.mem_append.mp (mem_of_downward_step i z (by omega) hgz
        (hlow.trans hpz.le) (hb ▸ hzb)) with h | h
    · exact h
    · have := List.mem_singleton.mp h
      omega
  · exact mem_before_upward_step i z (by omega) hgz (hb ▸ hup) (hzb.trans_lt hup)


/-- Any multiple of three entering 3p-3 forces p by the step after 3p. -/
theorem prime_mem_by_triple_of_arc_to_pred {i n p : ℕ} (hp : p.Prime)
    (h3 : 3 ≤ p) (ht : next (terms n) = 3*p)
    (hd : 3 ∣ (terms i).getLastD 0) (hb : next (terms i) = 3*p-3) : p ∈ terms (n+2) := by
  have hguard : (terms (i+1)).getLastD 0 = 3*p-3 := by
    simpa only [terms, List.getLastD_concat] using hb
  by_contra hf
  have ho := hp.odd_of_ne_two (by omega)
  have he : Even (3*p-3) := by obtain ⟨v, hv⟩ := ho; exact ⟨3*v, by omega⟩
  have hm := even_mem_before_triple_without_prime hp h3 ht hf (by omega : 0 < 3*p-3) he (by omega)
  obtain hc | ⟨j, hj, hlast⟩ := mem_history_index hm
  · omega
  have hji : j = i+1 := last_injective (hlast.trans hguard.symm)
  have hne : (terms i).getLastD 0 ≠ 3*p-3 := fun h =>
    (next_fresh (history_wellformed i).1).2 (hb ▸ h ▸ last_mem_history i)
  by_cases hup : (terms i).getLastD 0 < 3*p-3
  · apply hf (prime_mem_by_triple_of_covered_gap_at_pred hp h3 ht hguard ?_)
    intro z hpz hzt _ hz
    have hgz := (by decide : 1 < 3).trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < z)) (Nat.dvd_gcd hz hd))
    apply mem_of_upward_step i z (by omega) hgz (hb ▸ hup)
    rw [hb]
    obtain ⟨u, hu⟩ := hz
    omega
  · have hle : 3*p ≤ (terms i).getLastD 0 := by obtain ⟨v, hv⟩ := hd; omega
    have hg := (by decide : 1 < 3).trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < 3*p)) (Nat.dvd_gcd (dvd_mul_right 3 p) hd))
    have hold := mem_of_downward_step i (3*p) (by omega) hg (by omega) hle
    exact (next_fresh (history_wellformed n).1).2
      (ht ▸ mem_history_mono (by omega : i+1 ≤ n) hold)

private theorem sparse_ascent_sources {L X : ℕ}
    (hL : ¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r)
    (E : Finset ℕ) (he : ∀ x ∈ E, x ≤ X ∧ ∃ n,
      (terms n).getLastD 0 = x ∧ x < next (terms n)) :
    E.card ≤ (max L 2).factorial * (X.sqrt+1) + (max L 2 + 1)*X.primeCounting := by
  classical
  let C := max L 2
  apply bounded_cofactor_record_card_le E C C X
  · intro x hx
    obtain ⟨n, hsrc, _⟩ := (he x hx).2
    exact ⟨(by decide : 0 < 2).trans_le (hsrc ▸ (history_wellformed n).1), (he x hx).1⟩
  · intro x hx
    obtain ⟨n, hsrc, hup⟩ := (he x hx).2
    by_cases hs : ∀ r : ℕ, r.Prime → r ∣ x → r ≤ C
    · exact .inl hs
    push Not at hs
    obtain ⟨r, hr, hd, hlarge⟩ := hs
    have hLr := (le_max_left L 2).trans_lt hlarge
    have h2r := (le_max_right L 2).trans_lt hlarge
    obtain ⟨m, heq⟩ := hd
    have hm : 0 < m := by
      by_contra! h
      have hz : x = 0 := by simpa [show m = 0 by omega] using heq
      have := (history_wellformed n).1
      omega
    have hval := heq.trans (Nat.mul_comm r m)
    refine .inr ⟨r, m, hr, hm, ?_, hval⟩
    by_contra! hmc
    apply hL ⟨r, hr, hr.odd_of_ne_two (by omega), hLr, ?_⟩
    intro j hj hjL
    have hdv : r ∣ (terms n).getLastD 0 := hsrc ▸ (show r ∣ x from ⟨m, heq⟩)
    have hgc := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hj hr.pos))
      (Nat.dvd_gcd (dvd_mul_left r j) hdv))
    have hle : j*r ≤ x := hval ▸ Nat.mul_le_mul_right r (hjL.trans ((le_max_left L 2).trans hmc.le))
    exact occurs_of_upward_step n _ (Nat.mul_pos hj hr.pos) hgc (hsrc ▸ hup) (hle.trans hup.le)

private theorem sparse_ascent_endpoints {L X : ℕ}
    (hL : ¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r)
    (E : Finset ℕ) (he : ∀ x ∈ E, x ≤ X ∧ ∃ n,
      (terms n).getLastD 0 < x ∧ next (terms n) = x) :
    E.card ≤ (max L 2).factorial * (X.sqrt+1) + (max L 2 + 1)*X.primeCounting := by
  classical
  have picks (x : ℕ) (hx : x ∈ E) := (he x hx).2
  choose! n hup hend using picks
  let src (x : ℕ) := (terms (n x)).getLastD 0
  have inj : Set.InjOn src (↑E : Set ℕ) := by
    intro x hx y hy h
    have hi : n x = n y := last_injective h
    exact (hend x hx).symm.trans ((congrArg (fun j => next (terms j)) hi).trans (hend y hy))
  rw [← Finset.card_image_of_injOn inj]
  apply sparse_ascent_sources hL
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨(hup x hx).le.trans (he x hx).1, n x, rfl, (hup x hx).trans_eq (hend x hx).symm⟩

private theorem ascent_above_missing_triple {z y : ℕ} (hoz : Odd z) (h3z : 3 ∣ z)
    (hmiss : ¬∃ i, 1 ≤ i ∧ a i = z) (hoy : Odd y) (h3y : 3 ∣ y)
    (hlt : z < y) (hy : ∃ i, 1 ≤ i ∧ a i = y) :
    ∃ x, z < x ∧ x ≤ y ∧ ∃ n, (terms n).getLastD 0 < x ∧ next (terms n) = x := by
  classical
  have hdiff : y = z+6*((y-z)/6) := by
    obtain ⟨v, hv⟩ := hoz
    obtain ⟨w, hw⟩ := hoy
    omega
  have hex : ∃ j : ℕ, ∃ i, 1 ≤ i ∧ a i = z+6*j :=
    ⟨(y-z)/6, hdiff ▸ hy⟩
  let j := Nat.find hex
  have hocc : ∃ i, 1 ≤ i ∧ a i = z+6*j := Nat.find_spec hex
  have hj : 0 < j := by
    by_contra! h
    exact hmiss (by simpa [show j = 0 by omega] using hocc)
  have hjle : j ≤ (y-z)/6 := Nat.find_min' hex (hdiff ▸ hy)
  have hprev := Nat.find_min hex (show j-1 < j by omega)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, z+6*j = 6*u+9 := by
    obtain ⟨v, hv⟩ := hoz
    exact ⟨(z+6*j-9)/6, by omega⟩
  obtain ⟨m, hm⟩ := index_of_occurrence (by omega : 1 < z+6*j) hocc
  cases m with
  | zero => change 2 = z+6*j at hm; omega
  | succ n =>
    have hn : next (terms n) = z+6*j := by simpa only [terms, List.getLastD_concat] using hm
    have hf : 6*u+3 ∉ terms (n+3) := fun h =>
      hprev (occurs_of_mem ((show 6*u+3 = z+6*(j-1) by omega) ▸ h))
    have hs := (entry_at_skipped_odd_triple (hn.trans hu) hf).1
    exact ⟨z+6*j, by omega, by omega, n, by omega, hn⟩

open Classical in
/-- Unless the initial segments of prime rows have unbounded length, arbitrarily
high doubling intervals have arbitrarily small proportions of missing odd triples. -/
theorem prime_grids_or_dense_odd_triple_intervals :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r) ∨
    ∀ M B : ℕ, ∃ u > B, M*((Finset.Icc u (2*u)).filter
      (fun z => Odd z ∧ 3 ∣ z ∧ ¬∃ i, 1 ≤ i ∧ a i = z)).card < u := by
  classical
  by_cases hall : ∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r
  · exact .inl hall
  right
  obtain ⟨L, hL⟩ := Classical.not_forall.mp hall
  obtain ⟨q, hq, hoq, grid⟩ := prime_dilates_or_prime_intervals.resolve_left hall
  intro M B
  let C := max L 2
  let K := M*(9*q+1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_sqrt_primeCounting_lt 3
    (K*C.factorial) (K*(C+1)))
  obtain ⟨u, hu, hgrid⟩ := grid (max (max B N) (9*q))
  have hB : B < u := ((le_max_left B N).trans (le_max_left _ _)).trans_lt hu
  have hNu : N ≤ u := ((le_max_right B N).trans (le_max_left _ _)).trans hu.le
  have hqu : 9*q < u := (le_max_right _ _).trans_lt hu
  let missing := (Finset.Icc u (2*u)).filter (fun z =>
    Odd z ∧ 3 ∣ z ∧ ¬∃ i, 1 ≤ i ∧ a i = z)
  let ends := (Finset.range (3*u+1)).filter (fun x =>
    ∃ n, (terms n).getLastD 0 < x ∧ next (terms n) = x)
  have hcard := sparse_ascent_endpoints (X := 3*u) hL ends fun x hx =>
    ⟨by have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega, (Finset.mem_filter.mp hx).2⟩
  let pairs := ends ×ˢ Finset.range (9*q+1)
  have hsub : missing ⊆ pairs.image (fun p : ℕ × ℕ => p.1-p.2) := by
    intro z hz
    obtain ⟨hI, ho, h3, hf⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    let base := (6*q)*(z/(6*q))
    let y := base+9*q
    have hpos : 0 < 6*q := by have := hq.pos; omega
    have hrem := Nat.mod_lt z hpos
    have heq : z%(6*q)+base = z := Nat.mod_add_div _ _
    have hzy : z < y := by dsimp [y]; omega
    have hym : y ≤ z+9*q := by dsimp [y]; omega
    have h3y : 3 ∣ y := ⟨2*q*(z/(6*q))+3*q, by dsimp [y, base]; ring⟩
    have hqy : q ∣ y := ⟨6*(z/(6*q))+9, by dsimp [y, base]; ring⟩
    have hoy : Odd y := by
      have hb : Even base := ⟨3*q*(z/(6*q)), by dsimp [base]; ring⟩
      exact hb.add_odd ((by decide : Odd (9 : ℕ)).mul hoq)
    obtain ⟨x, hzx, hxy, hi⟩ := ascent_above_missing_triple ho h3 hf hoy h3y hzy
      (hgrid y (by omega) (by omega) hqy)
    have hxin : x ∈ ends := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
    exact Finset.mem_image.mpr ⟨(x, x-z), Finset.mem_product.mpr
      ⟨hxin, Finset.mem_range.mpr (by omega)⟩, by dsimp; omega⟩
  have hcount : missing.card ≤ ends.card*(9*q+1) := by
    simpa [pairs] using (Finset.card_le_card hsub).trans Finset.card_image_le
  have hest := hN u hNu
  refine ⟨u, hB, ?_⟩
  change M*missing.card < u
  calc
    M*missing.card ≤ M*(ends.card*(9*q+1)) := Nat.mul_le_mul_left _ hcount
    _ = K*ends.card := by dsimp [K]; ring
    _ ≤ K*(C.factorial*((3*u).sqrt+1)+(C+1)*(3*u).primeCounting) := Nat.mul_le_mul_left _ hcard
    _ ≤ K*C.factorial*((3*u).sqrt+1)+K*(C+1)*((3*u).primeCounting+1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
    _ < u := hest

open Classical in
private theorem arbitrarily_long_odd_triple_blocks_of_sparse_gaps
    (h : ∀ M B : ℕ, ∃ u > B, M*((Finset.Icc u (2*u)).filter
      (fun z => Odd z ∧ 3 ∣ z ∧ ¬ ∃ i, 1 ≤ i ∧ a i = z)).card < u) :
    ∀ B H : ℕ, ∃ z > B, Odd z ∧ 3 ∣ z ∧
      ∀ j ≤ H, ∃ i, 1 ≤ i ∧ a i = z+6*j := by
  classical
  intro B H
  let w := 6*(H+1)
  let M := 2*(w+9)
  obtain ⟨u, hu, hm⟩ := h M (B+M)
  let holes := (Finset.Icc u (2*u)).filter
    (fun z => Odd z ∧ 3 ∣ z ∧ ¬ ∃ i, 1 ≤ i ∧ a i = z)
  let C := holes.card
  change M*C < u at hm
  have hbudget : w*C+w+9 ≤ u := by
    dsimp only [M] at hu hm
    nlinarith only [hm, hu, Nat.zero_le C, Nat.zero_le B]
  let start (i : ℕ) := 6*(u/6)+9+w*i
  have hu6 := Nat.mod_add_div u 6
  have humod := Nat.mod_lt u (by decide : 0 < 6)
  have hlow (i : ℕ) : u < start i := by dsimp [start]; omega
  have shape (i j : ℕ) : Odd (start i+6*j) ∧ 3 ∣ start i+6*j := by
    refine ⟨⟨3*(u/6)+4+3*((H+1)*i)+3*j, ?_⟩, ⟨2*(u/6)+3+2*((H+1)*i)+2*j, ?_⟩⟩ <;>
      dsimp only [start, w] <;> ring
  by_contra hnone
  have hole (i : ℕ) : ∃ j ≤ H, ¬ ∃ n, 1 ≤ n ∧ a n = start i+6*j := by
    by_contra! hall
    obtain ⟨ho, hd⟩ := (show Odd (start i) ∧ 3 ∣ start i by simpa using shape i 0)
    exact hnone ⟨start i, by have := hlow i; omega, ho, hd, hall⟩
  choose j hj hmiss using hole
  have hordered {i l : ℕ} (hil : i < l) : start i+6*j i < start l+6*j l := by
    have hs := Nat.mul_le_mul_left w (show i+1 ≤ l from hil)
    rw [Nat.mul_succ] at hs
    have hwidth : 6*j i < w := by have := hj i; dsimp [w]; omega
    dsimp only [start]
    omega
  have hcard : (Finset.range (C+1)).card ≤ holes.card := by
    apply Finset.card_le_card_of_injOn (fun i => start i + 6*j i)
    · intro i hi
      change start i+6*j i ∈ holes
      have hiC : i ≤ C := by have := Finset.mem_range.mp hi; omega
      have hwi := Nat.mul_le_mul_left w hiC
      have hwidth : 6*j i < w := by have := hj i; dsimp [w]; omega
      have hbound : start i+6*j i ≤ 2*u := by dsimp only [start]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hlow i; omega, hbound⟩,
        (shape i _).1, (shape i _).2, hmiss i⟩
    · intro i _ l _ heq
      rcases lt_trichotomy i l with hlt | he | hgt
      · exact ((hordered hlt).ne heq).elim
      · exact he
      · exact ((hordered hgt).ne heq.symm).elim
  rw [Finset.card_range] at hcard
  change C+1 ≤ C at hcard
  omega

/-- Either arbitrarily large primes have arbitrarily long initial segments of
multiples in the sequence, or it covers arbitrarily long blocks of consecutive
odd multiples of three at arbitrarily high values. -/
theorem prime_grids_or_long_odd_triple_blocks :
    (∀ L : ℕ, ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r) ∨
    ∀ B H : ℕ, ∃ z > B, Odd z ∧ 3 ∣ z ∧
      ∀ j ≤ H, ∃ i, 1 ≤ i ∧ a i = z+6*j :=
  prime_grids_or_dense_odd_triple_intervals.imp_right arbitrarily_long_odd_triple_blocks_of_sparse_gaps

/-- A run sharing factors with an omitted k descends above k and visits every
    multiple of k that it crosses, even if the shared factor changes. -/
theorem compatible_run_sweeps_multiples {k i j : ℕ} (hk : 1 < k)
    (hmiss : ¬ ∃ t, 1 ≤ t ∧ a t = k) (hij : i ≤ j) (hi : k < (terms i).getLastD 0)
    (hrun : ∀ n, i ≤ n → n < j → 1 < ((terms n).getLastD 0).gcd k) :
    k < (terms j).getLastD 0 ∧ (terms j).getLastD 0 + (j-i) ≤ (terms i).getLastD 0 ∧
      ∀ z, k ∣ z → (terms j).getLastD 0 ≤ z → z ≤ (terms i).getLastD 0 → z ∈ terms j := by
  let x (n : ℕ) := (terms n).getLastD 0
  have step (n : ℕ) : x (n+1) = next (terms n) := by simp only [x, terms, List.getLastD_concat]
  have sweep (n : ℕ) (hn : i ≤ n) (hnj : n ≤ j) : k < x n ∧ x n + (n-i) ≤ x i ∧
      ∀ z, k ∣ z → x n ≤ z → z ≤ x i → z ∈ terms n := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨hi, by omega, ?_⟩
      intro z _ hlo hhi
      exact (le_antisymm hlo hhi) ▸ last_mem_history i
    | succ n hn ih =>
      obtain ⟨hlo, hwidth, hcovered⟩ := ih (by omega)
      have hg := hrun n hn (by omega)
      have hgc {z : ℕ} (hz : 0 < z) (hd : k ∣ z) : 1 < z.gcd (x n) :=
        hg.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz)
          (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hd) (Nat.gcd_dvd_left _ _)))
      have hdown : x (n+1) < x n := by
        by_contra! hle
        have hne : x n ≠ x (n+1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self n)) (last_injective h)
        exact hmiss (occurs_of_upward_step n k (by omega) (hgc (by omega) (dvd_refl k))
          (step n ▸ lt_of_le_of_ne hle hne) (step n ▸ hlo.le.trans hle))
      have habove : k < x (n+1) := lt_of_not_ge (fun h =>
        hmiss (occurs_of_downward_step n k (by omega) (hgc (by omega) (dvd_refl k))
          (step n ▸ h) hlo.le))
      refine ⟨habove, by omega, ?_⟩
      intro z hd hz hzi
      rcases le_total (x n) z with h | h
      · exact mem_history_mono (Nat.le_succ n) (hcovered z hd h hzi)
      · exact mem_of_downward_step n z (by omega) (hgc (by omega) hd) (step n ▸ hz) h
  exact sweep j hij le_rfl

/-- Two time-disjoint runs cannot have interlacing value intervals when the
    endpoints of the later run are multiples of k. -/
theorem compatible_run_intervals_laminar {k a b c e : ℕ} (hk : 1 < k)
    (hmiss : ¬ ∃ t, 1 ≤ t ∧ OMA.S_oeis_a386482.a t = k)
    (hab : a ≤ b) (hbc : b < c) (hce : c ≤ e)
    (ha : k < (terms a).getLastD 0) (hc : k < (terms c).getLastD 0)
    (hfirst : ∀ n, a ≤ n → n < b → 1 < ((terms n).getLastD 0).gcd k)
    (hsecond : ∀ n, c ≤ n → n < e → 1 < ((terms n).getLastD 0).gcd k)
    (hdc : k ∣ (terms c).getLastD 0) (hde : k ∣ (terms e).getLastD 0) :
    (terms e).getLastD 0 > (terms a).getLastD 0 ∨
    (terms c).getLastD 0 < (terms b).getLastD 0 ∨
    ((terms e).getLastD 0 < (terms b).getLastD 0 ∧ (terms a).getLastD 0 < (terms c).getLastD 0) := by
  obtain ⟨_, hba, covered⟩ := compatible_run_sweeps_multiples hk hmiss hab ha hfirst
  obtain ⟨_, hec, _⟩ := compatible_run_sweeps_multiples hk hmiss hce hc hsecond
  have outside {t : ℕ} (ht : b < t) (hd : k ∣ (terms t).getLastD 0) :
      (terms t).getLastD 0 < (terms b).getLastD 0 ∨ (terms a).getLastD 0 < (terms t).getLastD 0 := by
    by_contra! h
    rcases mem_history_index (covered _ hd h.1 h.2) with hone | ⟨u, hu, he⟩
    · have := (history_wellformed t).1
      omega
    · have := last_injective he
      omega
  have := outside hbc hdc
  have := outside (hbc.trans_le hce) hde
  omega

/-- Between the visits to the even multiples on either side of a missing odd
    coefficient, a step must cross the missing value from a source coprime to k. -/
theorem coprime_crossing_between_neighboring_even_multiples {k j : ℕ} (hk : 1 < k) (hj : 0 < j)
    (hmiss : ¬ ∃ t, 1 ≤ t ∧ a t = (2*j+1)*k) :
    ∃ l h n, (terms l).getLastD 0 = (2*j)*k ∧ (terms h).getLastD 0 = (2*j+2)*k ∧
      ((terms n).getLastD 0).Coprime k ∧
      ((l ≤ n ∧ n < h ∧ (terms n).getLastD 0 < (2*j+1)*k ∧ (2*j+1)*k < next (terms n)) ∨
       (h ≤ n ∧ n < l ∧ next (terms n) < (2*j+1)*k ∧ (2*j+1)*k < (terms n).getLastD 0)) := by
  classical
  let w := (2*j+1)*k
  let x (n : ℕ) := (terms n).getLastD 0
  have step (n : ℕ) : x (n+1) = next (terms n) := by simp only [x, terms, List.getLastD_concat]
  have hlow : 1 < (2*j)*k := hk.trans_le
    (by simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ 2*j by omega))
  have hleft : (2*j)*k < w := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hright : w < (2*j+2)*k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hhigh := hlow.trans (hleft.trans hright)
  obtain ⟨l, hL⟩ := index_of_occurrence hlow (all_positive_evens_occur _
    (by omega) (show Even ((2*j)*k) from ⟨j*k, by ring⟩))
  obtain ⟨h, hH⟩ := index_of_occurrence hhigh (all_positive_evens_occur _
    (by omega) (show Even ((2*j+2)*k) from ⟨(j+1)*k, by ring⟩))
  change x l = _ at hL
  change x h = _ at hH
  have ne (n : ℕ) : x n ≠ w := fun he =>
    hmiss (occurs_of_mem (he ▸ (show x n ∈ terms n from last_mem_history n)))
  have findStep (P : ℕ → Prop) {b e : ℕ} (hbe : b ≤ e) (hb : ¬P b) (he : P e) :
      ∃ n, b ≤ n ∧ n < e ∧ ¬P n ∧ P (n+1) := by
    induction e, hbe using Nat.le_induction with
    | base => exact (hb he).elim
    | succ n hbn ih =>
      by_cases hP : P n
      · obtain ⟨v, hbv, hvn, hv, hv'⟩ := ih hP
        exact ⟨v, hbv, by omega, hv, hv'⟩
      · exact ⟨n, hbn, Nat.lt_succ_self n, hP, he⟩
  have factor {n : ℕ} (hfactor : ¬(x n).Coprime k) : 1 < w.gcd (x n) := by
    change (x n).gcd k ≠ 1 at hfactor
    have hpos := Nat.gcd_pos_of_pos_right (x n) (by omega : 0 < k)
    exact (show 1 < (x n).gcd k by omega).trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < w))
      (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left k (2*j+1))) (Nat.gcd_dvd_left _ _)))
  rcases le_total l h with hlh | hhl
  · obtain ⟨n, hln, hnh, hna, hnb⟩ := findStep (fun i => w < x i) hlh (by omega) (by omega)
    have ha : x n < w := lt_of_le_of_ne (Nat.le_of_not_gt hna) (ne n)
    have hb : w < next (terms n) := step n ▸ hnb
    refine ⟨l, h, n, hL, hH, ?_, .inl ⟨hln, hnh, ha, hb⟩⟩
    by_contra hn
    exact hmiss (occurs_of_upward_step n w (by omega) (factor hn) (ha.trans hb) hb.le)
  · obtain ⟨n, hhn, hnl, hna, hnb⟩ := findStep (fun i => x i < w) hhl (by omega) (by omega)
    have ha : w < x n := lt_of_le_of_ne (Nat.le_of_not_gt hna) (ne n).symm
    have hb : next (terms n) < w := step n ▸ hnb
    refine ⟨l, h, n, hL, hH, ?_, .inr ⟨hhn, hnl, hb, ha⟩⟩
    by_contra hn
    exact hmiss (occurs_of_downward_step n w (by omega) (factor hn) hb.le ha.le)

/-- Every arithmetic progression of odd multiples of three has arbitrarily
large occurring terms, with no assumption on prime grids or on other rows. -/
theorem odd_triple_progression_occurs (k M B : ℕ) (ho : Odd k) (h3 : 3 ∣ k) (hM : 0 < M) :
    ∃ t > B, ∃ i, 1 ≤ i ∧ a i = k+(6*M)*t := by
  let s := 6*M
  have hs : 0 < s := by dsimp [s]; omega
  rcases prime_grids_or_long_odd_triple_blocks with grids | blocks
  · let L := max (2*s) (k+s*B)
    obtain ⟨r, hr, _, hL, hrow⟩ := grids L
    have hsr : s < r := by have := (le_max_left (2*s) (k+s*B)).trans_lt hL; omega
    have hcop : s.Coprime r := (hr.coprime_iff_not_dvd.mpr
      (fun h => hsr.not_ge (Nat.le_of_dvd hs h))).symm
    let c := Nat.chineseRemainder hcop k 0
    obtain ⟨j, hj⟩ := Nat.modEq_zero_iff_dvd.mp c.property.2
    have hcr : (c:ℕ) < s*r := Nat.chineseRemainder_lt_mul hcop k 0 hs.ne' hr.ne_zero
    have hjs : j < s := Nat.lt_of_mul_lt_mul_right
      (show j*r < s*r by rwa [Nat.mul_comm j r, ← hj])
    let x := (c:ℕ)+r*s
    have hcong : x ≡ k [MOD s] := Nat.add_mul_modulus_modEq_iff.mpr c.property.1
    have hxlarge : k+s*B < x := by
      have := (le_max_right (2*s) (k+s*B)).trans_lt hL
      have := Nat.le_mul_of_pos_right r hs
      dsimp [x]; omega
    have hktime : k ≤ x := by omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hktime).mp hcong.symm
    have hxt : x = k+s*t := by omega
    have htB : B < t := Nat.lt_of_mul_lt_mul_left (show s*B < s*t by omega)
    have hxval : (j+s)*r = x := by dsimp [x]; rw [hj]; ring
    have hcoef : j+s ≤ L := (by omega : j+s ≤ 2*s).trans (le_max_left _ _)
    exact ⟨t, htB, hxval.trans hxt ▸ hrow (j+s) (by omega) hcoef⟩
  · obtain ⟨z, hz, hzo, h3z, hblock⟩ := blocks (k+s*B) M
    let t := (z-k)/s+1
    have hmul : s*t = s*((z-k)/s)+s := by simp [t, Nat.mul_add]
    have hrem := Nat.mod_lt (z-k) hs
    have hdiv := Nat.mod_add_div (z-k) s
    have hlo : z < k+s*t := by omega
    have hhi : k+s*t ≤ z+s := by omega
    have htB : B < t := Nat.lt_of_mul_lt_mul_left (show s*B < s*t by omega)
    obtain ⟨j, hj, hval⟩ : ∃ j ≤ M, z+6*j = k+s*t := by
      obtain ⟨v, hv⟩ := ho
      obtain ⟨w, hw⟩ := hzo
      have h6 : s*t = 6*(M*t) := by dsimp [s]; ring
      change k+s*t ≤ z+6*M at hhi
      exact ⟨(k+s*t-z)/6, by omega, by omega⟩
    exact ⟨t, htB, hval ▸ hblock j hj⟩

/-- At a new even record an even parent has exhausted the smaller evens.
    A descending odd parent lies exactly its least prime factor above the record. -/
theorem even_record_entry_structure {n R : ℕ} (hn : next (terms n) = R) (_he : Even R)
    (hrec : ∀ v ∈ terms n, Even v → v < R) :
    (Even ((terms n).getLastD 0) ∧ ∀ z, 0 < z → z < R → Even z → z ∈ terms n) ∨
    (Odd ((terms n).getLastD 0) ∧ ((terms n).getLastD 0 < R ∨
      (terms n).getLastD 0 = R + ((terms n).getLastD 0).minFac)) := by
  let x := (terms n).getLastD 0
  have hx : 2 ≤ x := (history_wellformed n).1
  have hR : 2 ≤ R := hn ▸ (next_fresh (history_wellformed n).1).1
  rcases Nat.even_or_odd x with hxe | hxo
  · refine .inl ⟨hxe, ?_⟩
    have hup := hrec x (last_mem_history n) hxe
    intro z hz hlt hze
    have hg := (by decide : 1 < 2).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hz)
      (Nat.dvd_gcd hze.two_dvd hxe.two_dvd))
    exact mem_before_upward_step n z hz hg (hn ▸ hup) (hn ▸ hlt)
  refine .inr ⟨hxo, ?_⟩
  rcases powpred_direction hn (by omega) with hdown | hup
  · right
    let d := x.minFac
    have hd := Nat.minFac_prime (by omega : x ≠ 1)
    have hddiv : d ∣ x := Nat.minFac_dvd _
    have hlt : R < x := Finset.mem_range.mp (Finset.mem_filter.mp hdown).1
    have hg : 1 < R.gcd x := (Finset.mem_filter.mp hdown).2.2.2
    have dle : d ≤ x-R := (Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_right R x)).trans
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (Nat.gcd_dvd_right R x) (Nat.gcd_dvd_left R x)))
    have hE : Even (x-d) := by
      obtain ⟨b, hb⟩ := hxo.of_dvd_nat hddiv
      obtain ⟨a, ha⟩ := hxo
      exact ⟨a-b, by omega⟩
    have hgc := hd.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega : 0 < x-d))
      (Nat.dvd_gcd (Nat.dvd_sub hddiv (dvd_refl d)) hddiv))
    have hm := mem_of_downward_step n (x-d) (by omega) hgc (by omega) (Nat.sub_le _ _)
    rcases List.mem_append.mp hm with hold | hlast
    · have := hrec (x-d) hold hE
      change x = R+d
      omega
    · have := (List.mem_singleton.mp hlast).trans hn
      change x = R+d
      omega
  · exact .inl hup.1

/-- When the odd part of a record is a power of p, a jump past the previous
    even number forces p if R/p+1 has a nontrivial divisor smaller than p. -/
theorem prime_before_even_record_gap {n R e f p r : ℕ} (hp : p.Prime)
    (he : 0 < e) (hform : R = 2^e*p^(f+1)) (hn : next (terms n) = R)
    (hgap : ∀ v ∈ terms n, Even v → v < R-2)
    (hr : 1 < r) (hrp : r < p) (hrdiv : r ∣ 2^e*p^f+1) : p ∈ terms n := by
  let x := (terms n).getLastD 0
  have hx : 2 ≤ x := (history_wellformed n).1
  have hRtwo : 2 ∣ R := hform ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt he)) _
  have hRe := even_iff_two_dvd.mpr hRtwo
  have hform' : R = (2^e*p^f)*p := by rw [hform, pow_succ, Nat.mul_assoc]
  have hcoeff : 2 ≤ 2^e*p^f := by
    have htwo : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    exact htwo.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hbig : p < R := by
    rw [hform']
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < 2^e*p^f) hp.pos
  have hp2 := hp.two_le
  have only_p {q : ℕ} (hq : q.Prime) (hoq : Odd q) (hd : q ∣ R) : q = p := by
    rw [hform] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have htwo := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
      exact ((by decide : ¬ Odd (2 : ℕ)) (htwo ▸ hoq)).elim
    · exact ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
  rcases even_record_entry_structure hn hRe (fun v hv hev => (hgap v hv hev).trans_le (Nat.sub_le _ _))
      with ⟨_, hfull⟩ | ⟨hxo, hup | hdown⟩
  · have hE : Even (R-2) := by obtain ⟨a, ha⟩ := hRe; exact ⟨a-1, by omega⟩
    exact (lt_irrefl _ (hgap (R-2) (hfull _ (by omega) (by omega) hE) hE)).elim
  · have hg : 1 < R.gcd x := (powpred_direction hn (by omega)).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : R.gcd x ≠ 1)
    have hqx := hqd.trans (Nat.gcd_dvd_right R x)
    have hpdiv : p ∣ x := only_p hq (hxo.of_dvd_nat hqx) (hqd.trans (Nat.gcd_dvd_left R x)) ▸ hqx
    exact mem_before_upward_step n p hp.pos
      (by change 1 < p.gcd x; simpa only [Nat.gcd_eq_left hpdiv] using hp.one_lt) (hn ▸ hup) (hn ▸ hbig)
  · change x = R+x.minFac at hdown
    have hd := Nat.minFac_prime (by omega : x ≠ 1)
    have hdx := Nat.minFac_dvd x
    have heq : x.minFac = p := only_p hd (hxo.of_dvd_nat hdx) (by
      have hs : x-x.minFac = R := by omega
      exact hs ▸ Nat.dvd_sub hdx (dvd_refl x.minFac))
    have hxform : x = (2^e*p^f+1)*p := by
      rw [Nat.add_mul, Nat.one_mul, ← hform', ← heq]
      exact hdown
    have hrx : r ∣ x := hxform ▸ dvd_mul_of_dvd_left hrdiv p
    have := Nat.minFac_le_of_dvd hr hrx
    omega

/-- For odd e and primes greater than three, the factor three supplies the
    obstruction at every even record jump to 2^e*p. -/
theorem prime_before_odd_power_two_record_gap {n e p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (he : Odd e) (hn : next (terms n) = 2^e*p)
    (hgap : ∀ v ∈ terms n, Even v → v < 2^e*p-2) : p ∈ terms n := by
  have hepos : 0 < e := by obtain ⟨a, ha⟩ := he; omega
  apply prime_before_even_record_gap (e := e) (f := 0) hp
    hepos (by simp) hn hgap (by decide : 1 < 3) h3
  simpa using (he.nat_add_dvd_pow_add_pow (x := 2) (y := 1))

/-- A power of two attained as an even record lies between the consecutive
    record values R-2 and R+2, and its next term is R+2. -/
theorem power_two_even_record_neighbors {n e R : ℕ} (hR : R = 2^e)
    (hbig : 2 < R) (hn : next (terms n) = R) (hrec : ∀ v ∈ terms n, Even v → v < R) :
    R-2 ∈ terms n ∧ (∀ v ∈ terms n, Even v → v ≤ R-2) ∧ next (terms (n+1)) = R+2 := by
  have he : 0 < e := by
    by_contra! h
    simp [show e = 0 by omega] at hR
    omega
  have hRe : Even R := even_iff_two_dvd.mpr (hR ▸ dvd_pow_self 2 (Nat.ne_of_gt he))
  have even_of_compatible {z : ℕ} (hg : 1 < z.gcd R) : Even z := by
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : z.gcd R ≠ 1)
    have hqR := hd.trans (Nat.gcd_dvd_right z R)
    rw [hR] at hqR
    have heq := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hqR)).resolve_left hq.ne_one
    exact even_iff_two_dvd.mpr (heq ▸ hd.trans (Nat.gcd_dvd_left z R))
  have hcommon : 1 < ((terms n).getLastD 0).gcd R := by
    rw [Nat.gcd_comm]
    exact (powpred_direction hn (by omega)).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have hfull := ((even_record_entry_structure hn hRe hrec).resolve_right
    (fun h => (Nat.not_even_iff_odd.mpr h.1) (even_of_compatible hcommon))).2
  have hpred : Even (R-2) := by obtain ⟨j, hj⟩ := hRe; exact ⟨j-1, by omega⟩
  refine ⟨hfull _ (by omega) (by omega) hpred, ?_, ?_⟩
  · intro v hv hev
    have hvlt := hrec v hv hev
    obtain ⟨j, hj⟩ := hRe
    obtain ⟨k, hk⟩ := hev
    omega
  · let y := next (terms (n+1))
    have hypos := (next_fresh (history_wellformed (n+1)).1).1
    have hyfree : y ∉ terms (n+1) := (next_fresh (history_wellformed (n+1)).1).2
    have hcur : (terms (n+1)).getLastD 0 = R := by simpa only [terms, List.getLastD_concat] using hn
    have hypos' : 0 < y := by change 2 ≤ y at hypos; omega
    rcases powpred_direction (L := terms (n+1)) (x := y) rfl hypos' with hdown | ⟨hup, hg⟩
    · obtain ⟨hr, _, _, hyg⟩ := Finset.mem_filter.mp hdown
      exact (hyfree (mem_history_mono (Nat.le_succ n)
        (hfull y hypos' (hcur ▸ Finset.mem_range.mp hr) (even_of_compatible (hcur ▸ hyg))))).elim
    have hye := even_of_compatible (hcur ▸ hg)
    have hnextE : Even (R+2) := hRe.add (by decide : Even (2 : ℕ))
    have hle : y ≤ R+2 := by
      by_contra! hlt
      have hgc := (by decide : 1 < 2).trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left R (by omega : 0 < R+2)) (Nat.dvd_gcd hnextE.two_dvd hRe.two_dvd))
      have hm := mem_before_upward_step (n+1) (R+2) (by omega) (hcur ▸ hgc) hup hlt
      rcases List.mem_append.mp hm with h | h
      · have := hrec (R+2) h hnextE
        omega
      · have := (List.mem_singleton.mp h).trans hn
        omega
    change y = R+2
    obtain ⟨j, hj⟩ := hRe
    obtain ⟨k, hk⟩ := hye
    omega

/-- If 2p is an even record for a prime p at least five, the immediately
    following even record is 3p-3, reached through p and 3p. -/
theorem next_even_record_after_double_prime {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : next (terms n) = 2*p) (hrec : ∀ v ∈ terms n, Even v → v < 2*p) :
    next (terms (n+1)) = p ∧ next (terms (n+2)) = 3*p ∧ next (terms (n+3)) = 3*p-3 ∧
      ∀ v ∈ terms (n+3), Even v → v ≤ 2*p := by
  have ho := hp.odd_of_ne_two (by omega)
  have hclear := no_prime_multiple_before_double hp ho (hn ▸ (next_fresh (history_wellformed n).1).2)
  have hg : 1 < ((terms n).getLastD 0).gcd (2*p) := by
    rw [Nat.gcd_comm]
    exact (powpred_direction hn (by omega)).elim (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have he := even_iff_two_dvd.mpr ((factor_of_semiprime_gcd Nat.prime_two hp hg).resolve_right
    (hclear _ (last_mem_history n)))
  have hfull := ((even_record_entry_structure hn (show Even (2*p) from ⟨p, by omega⟩) hrec).resolve_right
    fun h => (Nat.not_even_iff_odd.mpr h.1) he).2
  have hcur : (terms (n+1)).getLastD 0 = 2*p := by simpa only [terms, List.getLastD_concat] using hn
  have hf {v : ℕ} (hd : p ∣ v) (hne : v ≠ 2*p) : v ∉ terms (n+1) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hclear v h hd
    · exact hne ((List.mem_singleton.mp h).trans hn)
  have hprime := next_double_prime _ p hp hcur (hf (dvd_refl p) (by omega))
    (fun z hz hlt hev => mem_history_mono (Nat.le_succ n) (hfull z hz hlt hev))
  have hcur' : (terms (n+2)).getLastD 0 = p := by simpa only [terms, List.getLastD_concat] using hprime
  have htr : 3*p ∉ terms (n+2) := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hf (dvd_mul_left p 3) (by omega) h
    · have := (List.mem_singleton.mp h).trans hprime
      omega
  have htriple := next_triple_prime hp hcur'
    (mem_history_mono (Nat.le_succ (n+1)) (hcur ▸ last_mem_history (n+1))) htr
  have hmax (v : ℕ) (hv : v ∈ terms (n+3)) (hev : Even v) : v ≤ 2*p := by
    rcases List.mem_append.mp hv with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (hrec v h hev).le
        · exact ((List.mem_singleton.mp h).trans hn).le
      · have := (List.mem_singleton.mp h).trans hprime
        omega
    · have heq := (List.mem_singleton.mp h).trans htriple
      exact ((Nat.not_even_iff_odd.mpr ((by decide : Odd (3 : ℕ)).mul ho)) (heq ▸ hev)).elim
  obtain ⟨a, ha⟩ := ho
  have hlast : (terms (n+3)).getLastD 0 = 6*a+3 := by
    have h : (terms (n+3)).getLastD 0 = 3*p := by simpa only [terms, List.getLastD_concat] using htriple
    omega
  have hf' : 6*a ∉ terms (n+3) := by
    intro h
    have := hmax (6*a) h ⟨3*a, by omega⟩
    omega
  exact ⟨hprime, htriple, (next_odd_triple_even (by omega : 0 < a) hlast hf').trans (by omega), hmax⟩

private theorem even_witness_before_semiprime_at_prime {n q s : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hoq : Odd q) (hos : Odd s)
    (hcur : (terms n).getLastD 0 = q) (hmem : s*q ∈ terms n) :
    ∃ e ∈ terms n, Even e ∧ s*q-s ≤ e := by
  have hq2 := hq.two_le
  have hs2 := hs.two_le
  have hprod : q < s*q := by nlinarith
  have hslt : s < s*q := by nlinarith
  obtain ⟨j, hjn, hj⟩ := (mem_history_index hmem).resolve_left (by omega)
  cases j with
  | zero =>
    have h : 2 = s*q := hj
    omega
  | succ i =>
    have hn : next (terms i) = s*q := by simpa only [terms, List.getLastD_concat] using hj
    rcases powpred_direction hn (by omega) with hdown | ⟨hup, hg⟩
    · obtain ⟨e, hm, he, _, h⟩ := even_witness_before_odd hn (hos.mul hoq) (by omega)
      have := h (Finset.mem_range.mp (Finset.mem_filter.mp hdown).1)
      exact ⟨e, mem_history_mono (by omega : i ≤ n) hm, he, by omega⟩
    · have hnq : q ∉ terms i := by
        intro hm
        obtain ⟨l, hli, hl⟩ := (mem_history_index hm).resolve_left hq.ne_one
        have := last_injective (hl.trans hcur.symm)
        omega
      have hgs : s ∣ (terms i).getLastD 0 := by
        obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (by omega : (s*q).gcd ((terms i).getLastD 0) ≠ 1)
        have hrs := hrg.trans (Nat.gcd_dvd_right _ _)
        rcases hr.dvd_mul.mp (hrg.trans (Nat.gcd_dvd_left _ _)) with hd | hd
        · exact (((Nat.dvd_prime hs).mp hd).resolve_left hr.ne_one) ▸ hrs
        · have hdq : q ∣ (terms i).getLastD 0 :=
            (((Nat.dvd_prime hq).mp hd).resolve_left hr.ne_one) ▸ hrs
          exact (hnq (mem_before_upward_step i q hq.pos
            (by simpa only [Nat.gcd_eq_left hdq] using hq.one_lt)
            (hn ▸ hup) (hn ▸ hprod))).elim
      have hd : s ∣ s*q-s := Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl s)
      have hgood := hs.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left ((terms i).getLastD 0) (show 0 < s*q-s by omega))
        (Nat.dvd_gcd hd hgs))
      have hm := mem_before_upward_step i (s*q-s) (by omega) hgood (hn ▸ hup) (hn ▸ by omega)
      refine ⟨_, mem_history_mono (by omega : i ≤ n) hm, ?_, le_rfl⟩
      obtain ⟨a, ha⟩ := hos.mul hoq
      obtain ⟨b, hb⟩ := hos
      exact ⟨a-b, by omega⟩

private theorem strictly_earlier_even_for_large_even {n z : ℕ} (hn : next (terms n) = z)
    (hz : 30 < z) (he : Even z) : ∃ e ∈ terms n, Even e ∧ 2*z < 3*e := by
  let q := (terms n).getLastD 0
  have hq2 : 2 ≤ q := (history_wellformed n).1
  have hne : q ≠ z := fun h => (hn ▸ (next_fresh (history_wellformed n).1).2)
    (h ▸ last_mem_history n)
  by_cases hu : q < z
  · by_cases hp : q.Prime
    · have hg : 1 < z.gcd q := (powpred_direction hn (by omega)).elim
        (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
      have hd := prime_divides_of_gcd hp hg
      have used {v : ℕ} (hv : 0 < v) (hdv : q ∣ v) (hl : v < z) : v ∈ terms n :=
        mem_before_upward_step n v hv (by change 1 < v.gcd q; rwa [Nat.gcd_eq_right hdv])
          (hn ▸ hu) (hn ▸ hl)
      by_cases hbig : 6*q < z
      · refine ⟨z-2*q, used (by omega) (Nat.dvd_sub hd (dvd_mul_left q 2)) (by omega), ?_, by omega⟩
        obtain ⟨b, hb⟩ := he
        exact ⟨b-q, by omega⟩
      have ho := hp.odd_of_ne_two (by omega)
      have hdz : 2*q ∣ z := ho.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd he.two_dvd hd
      have h2z := Nat.le_of_dvd (show 0 < z by omega) hdz
      have hn2 : z ≠ 2*q := by
        intro h
        have hf : 2*q ∉ terms n := h ▸ hn ▸ (next_fresh (history_wellformed n).1).2
        exact no_prime_multiple_before_double hp ho hf q (last_mem_history n) (dvd_refl _)
      have h4z := Nat.le_of_dvd (show 0 < z-2*q by omega) (Nat.dvd_sub hdz (dvd_refl _))
      by_cases h4 : z = 4*q
      · have hm := used (v := 3*q) (by omega) (dvd_mul_left q 3) (by omega)
        obtain ⟨e, hm, hev, hb⟩ := even_witness_before_semiprime_at_prime hp Nat.prime_three ho
          (by decide) rfl hm
        have hq9 : 9 < q := by
          by_contra! hl
          have hx : q = 8 ∨ q = 9 := by omega
          rcases hx with h | h
          · exact (by decide : ¬ Nat.Prime 8) (h ▸ hp)
          · exact (by decide : ¬ Nat.Prime 9) (h ▸ hp)
        exact ⟨e, hm, hev, by omega⟩
      · have hd4 : 2*q ∣ 4*q := ⟨2, by ring⟩
        have h6z := Nat.le_of_dvd (show 0 < z-4*q by omega) (Nat.dvd_sub hdz hd4)
        have hm := used (v := 5*q) (by omega) (dvd_mul_left q 5) (by omega)
        obtain ⟨e, hm, hev, hb⟩ := even_witness_before_semiprime_at_prime hp (by decide : Nat.Prime 5)
          ho (by decide) rfl hm
        exact ⟨e, hm, hev, by omega⟩
    · let d := q.minFac
      have hd : d.Prime := Nat.minFac_prime (by omega : q ≠ 1)
      have hdpos := hd.pos
      have hsq : d*d ≤ q := by
        simpa only [d, pow_two] using Nat.minFac_sq_le_self (by omega : 0 < q) hp
      have h6 : 6*d < z := by
        by_cases hh : d ≤ 5
        · omega
        · exact ((Nat.mul_le_mul_right d (by omega : 6 ≤ d)).trans hsq).trans_lt hu
      let t := (z-1)/(2*d)
      let e := 2*d*t
      have hdiv : (z-1) % (2*d) + e = z-1 := Nat.mod_add_div _ _
      have hrem := Nat.mod_lt (z-1) (show 0 < 2*d by omega)
      have hepos : 0 < e := by omega
      have hde : d ∣ e := (dvd_mul_left d 2).trans (dvd_mul_right _ t)
      have hgc := hd.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left q hepos) (Nat.dvd_gcd hde (Nat.minFac_dvd q)))
      have hm := mem_before_upward_step n e hepos hgc (hn ▸ hu) (hn ▸ (by omega))
      exact ⟨e, hm, ⟨d*t, by dsimp [e]; ring⟩, by omega⟩
  · rcases Nat.even_or_odd q with hqe | hqo
    · exact ⟨q, last_mem_history n, hqe, by omega⟩
    · obtain ⟨e, hm, hev, hb⟩ := odd_has_large_even (x := q) (last_mem_history n) hqo hq2
      exact ⟨e, hm, hev, by omega⟩

/-- Before any even term at least 3p-3, the even term 2p has occurred. -/
theorem double_before_even_near_triple {n p z : ℕ} (hp : 12 ≤ p) (hm : z ∈ terms n)
    (he : Even z) (hz : 3*p-3 ≤ z) : 2*p ∈ terms n := by
  induction n generalizing z with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  | succ n ih =>
    rcases List.mem_append.mp hm with hold | hnew
    · exact mem_history_mono (Nat.le_succ n) (ih hold he hz)
    have hnext := (List.mem_singleton.mp hnew).symm
    obtain ⟨e, hm, ⟨b, hb⟩, hsize⟩ := strictly_earlier_even_for_large_even hnext (by omega) he
    by_contra hf
    have hne : e ≠ 2*p := fun h => hf (h ▸ mem_history_mono (Nat.le_succ n) hm)
    obtain ⟨c, hc, _, hcb⟩ := even_gap_current (n := n+1) (by omega : 0 < p)
      (by omega : p < b) (show 2*b ∈ terms (n+1) by
        simpa only [two_mul, ← hb] using mem_history_mono (Nat.le_succ n) hm) hf
    have hlast : (terms (n+1)).getLastD 0 = z := by
      simpa only [terms, List.getLastD_concat] using hnext
    exact hf (mem_history_mono (Nat.le_succ n) (ih hm ⟨b, hb⟩ (by omega)))

/-- A late passage 2p, p, 3p continues at the new even record 3p-3. -/
theorem even_record_after_double_prime_pulse {n p : ℕ} (hp : p.Prime) (hlarge : 12 ≤ p)
    (hdouble : (terms n).getLastD 0 = 2*p) (hprime : next (terms n) = p)
    (htriple : next (terms (n+1)) = 3*p) :
    next (terms (n+2)) = 3*p-3 ∧ ∀ e ∈ terms (n+2), Even e → e < 3*p-3 := by
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  have hrec : ∀ e ∈ terms n, Even e → e < 3*p-3 := by
    cases n with
    | zero =>
      have h : 2 = 2*p := hdouble
      omega
    | succ i =>
      have hn : next (terms i) = 2*p := by simpa only [terms, List.getLastD_concat] using hdouble
      intro e he hev
      rcases List.mem_append.mp he with h | h
      · by_contra! hlarge'
        exact (hn ▸ (next_fresh (history_wellformed i).1).2)
          (double_before_even_near_triple hlarge h hev hlarge')
      · have heq := (List.mem_singleton.mp h).trans hn
        omega
  have hrec' : ∀ e ∈ terms (n+2), Even e → e < 3*p-3 := by
    intro e hm hev
    obtain ⟨c, hc⟩ := hev
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hrec e h ⟨c, hc⟩
      · have := (List.mem_singleton.mp h).trans hprime
        omega
    · have := (List.mem_singleton.mp h).trans htriple
      omega
  have hx : (terms (n+2)).getLastD 0 = 6*b+3 := by
    simpa only [terms, List.getLastD_concat] using (htriple.trans (by omega))
  have hfree : 6*b ∉ terms (n+2) := fun h => by
    have := hrec' _ h ⟨3*b, by omega⟩
    omega
  exact ⟨(next_odd_triple_even (by omega : 0 < b) hx hfree).trans (by omega), hrec'⟩

/-- At the even value two above a record, the preceding multiple of its
    least odd prime divisor has appeared or is the very next term. -/
theorem odd_neighbor_after_even_record {n R r : ℕ} (hR : 0 < R) (hE : Even R)
    (hmem : R ∈ terms n) (hmax : ∀ v ∈ terms n, Even v → v ≤ R)
    (hr : r.Prime) (hor : Odd r) (hd : r ∣ R+2)
    (hmin : ∀ q : ℕ, q.Prime → Odd q → q ∣ R+2 → r ≤ q) :
    ∃ m, n ≤ m ∧ (terms m).getLastD 0 = R+2 ∧
      (R+2-r ∈ terms m ∨ next (terms m) = R+2-r) := by
  obtain ⟨m, hnm, hx, hfull⟩ := after_even_record hR hE hmem hmax
  refine ⟨m, hnm, hx, ?_⟩
  by_cases hm : R+2-r ∈ terms m
  · exact .inl hm
  right
  have hbase : Even (R+2) := hE.add (by decide : Even (2 : ℕ))
  have hlt : r < R+2 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
    (fun heq => Nat.not_even_iff_odd.mpr hor (heq ▸ hbase))
  have hpos := hr.pos
  have hg := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (R+2)
    (show 0 < R+2-r by omega)) (Nat.dvd_gcd (Nat.dvd_sub hd (dvd_refl r)) hd))
  have hcan : R+2-r ∈ below (terms m) := by
    simp only [below, Finset.mem_filter, Finset.mem_range, hx]
    exact ⟨by omega, by omega, hm, hg⟩
  rw [next, if_pos ⟨_, hcan⟩]
  apply le_antisymm _ (Finset.le_sup (f := id) hcan)
  apply Finset.sup_le
  intro u hu
  change u ≤ R+2-r
  simp only [below, Finset.mem_filter, Finset.mem_range, hx] at hu
  obtain ⟨hub, hu, hfresh, hgood⟩ := hu
  have huo := Nat.not_even_iff_odd.mp (fun hev => hfresh (hfull u hu hub hev))
  obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd hgood.ne'
  have hqu := hdq.trans (Nat.gcd_dvd_left _ _)
  have hqb := hdq.trans (Nat.gcd_dvd_right _ _)
  have hsmall := hmin q hq (huo.of_dvd_nat hqu) hqb
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hub) (Nat.dvd_sub hqb hqu)
  omega

/-- If seven is the least odd prime divisor of 3p-1 after a large double
    prime pulse, the sequence reaches 3p-8, a number congruent to one modulo three. -/
theorem seven_neighbor_after_double_prime_pulse {n p : ℕ} (hp : p.Prime) (hlarge : 12 ≤ p)
    (hdouble : (terms n).getLastD 0 = 2*p) (hprime : next (terms n) = p)
    (htriple : next (terms (n+1)) = 3*p) (h7 : 7 ∣ 3*p-1) (h5 : ¬5 ∣ 3*p-1) :
    (3*p-8)%3 = 1 ∧ ∃ t, 1 ≤ t ∧ a t = 3*p-8 := by
  refine ⟨by omega, ?_⟩
  obtain ⟨hn, hmax⟩ := even_record_after_double_prime_pulse hp hlarge hdouble hprime htriple
  have hm : 3*p-3 ∈ terms (n+3) := List.mem_append_right _ (List.mem_singleton.mpr hn.symm)
  have hbound (v : ℕ) (hv : v ∈ terms (n+3)) (he : Even v) : v ≤ 3*p-3 := by
    rcases List.mem_append.mp hv with h | h
    · exact (hmax v h he).le
    · exact ((List.mem_singleton.mp h).trans hn).le
  have heven : Even (3*p-3) := by
    obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨3*b, by omega⟩
  have hbase : 3*p-3+2 = 3*p-1 := by omega
  have hleast (q : ℕ) (hq : q.Prime) (hoq : Odd q) (hdq : q ∣ 3*p-3+2) : 7 ≤ q := by
    rw [hbase] at hdq
    have h3 : q ≠ 3 := by rintro rfl; omega
    have h5' : q ≠ 5 := fun h => h5 (h ▸ hdq)
    obtain ⟨b, hb⟩ := hoq
    have := hq.two_le
    omega
  obtain ⟨m, _, _, h⟩ := odd_neighbor_after_even_record (by omega : 0 < 3*p-3)
    heven hm hbound (by decide : Nat.Prime 7) (by decide) (hbase ▸ h7) hleast
  have hz : 3*p-3+2-7 = 3*p-8 := by omega
  rw [hz] at h
  rcases h with h | h
  · exact occurs_of_mem h
  · exact occurs_of_mem (n := m+1) (List.mem_append_right _ (List.mem_singleton.mpr h.symm))

/-- The first nondecreasing edge among the next H steps starts no higher than the initial term. -/
theorem first_ascent_within_steps {n H : ℕ}
    (hbad : ∃ d < H, (terms (n+d)).getLastD 0 ≤ next (terms (n+d))) :
    ∃ d < H, (terms (n+d)).getLastD 0 ≤ (terms n).getLastD 0 ∧
      (terms (n+d)).getLastD 0 < next (terms (n+d)) ∧
      ∀ j < d, next (terms (n+j)) < (terms (n+j)).getLastD 0 := by
  classical
  let P (j : ℕ) := (terms (n+j)).getLastD 0 ≤ next (terms (n+j))
  obtain ⟨s, hs, hbad'⟩ := hbad
  have hex : ∃ j, P j := ⟨s, hbad'⟩
  let d := Nat.find hex
  have hd : d < H := (Nat.find_min' hex (show P s from hbad')).trans_lt hs
  have hprev (j : ℕ) (hj : j < d) : next (terms (n+j)) < (terms (n+j)).getLastD 0 :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hstep (j : ℕ) : (terms (n+(j+1))).getLastD 0 = next (terms (n+j)) := by
    rw [show n+(j+1) = (n+j)+1 by omega, terms, List.getLastD_concat]
  have bound (j : ℕ) (hj : j ≤ d) : (terms (n+j)).getLastD 0 ≤ (terms n).getLastD 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hstep j]
      exact (hprev j (by omega)).le.trans (ih (by omega))
  have hne : (terms (n+d)).getLastD 0 ≠ next (terms (n+d)) := by
    intro he
    have ht := last_injective (he.trans (hstep d).symm)
    omega
  exact ⟨d, hd, bound d le_rfl, lt_of_le_of_ne (Nat.find_spec hex) hne, hprev⟩

open Classical in
/-- An ascent source can spoil H consecutive future steps for at most H distinct starting values. -/
theorem card_starts_with_ascent_within_steps (E : Finset ℕ) (X H : ℕ)
    (he : ∀ z ∈ E, z ≤ X ∧ ∃ n, (terms n).getLastD 0 = z ∧
      ∃ d < H, (terms (n+d)).getLastD 0 ≤ next (terms (n+d))) :
    E.card ≤ H*((Finset.Icc 2 X).filter
      (fun x => ∃ n, (terms n).getLastD 0 = x ∧ x < next (terms n))).card := by
  classical
  let sources := (Finset.Icc 2 X).filter
    (fun x => ∃ n, (terms n).getLastD 0 = x ∧ x < next (terms n))
  have choose_start (z : ℕ) (hz : z ∈ E) : ∃ n d : ℕ, d < H ∧
      (terms (n+d)).getLastD 0 ≤ X ∧ (terms (n+d)).getLastD 0 < next (terms (n+d)) ∧
      (terms n).getLastD 0 = z := by
    obtain ⟨hzX, n, hn, hbad⟩ := he z hz
    obtain ⟨d, hd, hlo, hup, _⟩ := first_ascent_within_steps hbad
    exact ⟨n, d, hd, hlo.trans (hn ▸ hzX), hup, hn⟩
  choose! n d hd hx hu hn using choose_start
  let f (z : ℕ) := (d z, (terms (n z+d z)).getLastD 0)
  have hc : E.card ≤ ((Finset.range H).product sources).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hd z hz), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(history_wellformed _).1, hx z hz⟩, n z+d z, rfl, hu z hz⟩⟩
    · intro z hz w hw heq
      have hdist : d z = d w := congrArg Prod.fst heq
      have htime : n z+d z = n w+d w := last_injective (congrArg Prod.snd heq)
      have heidx : n z = n w := by omega
      exact (hn z hz).symm.trans ((congrArg (fun i => (terms i).getLastD 0) heidx).trans (hn w hw))
  change E.card ≤ ((Finset.range H) ×ˢ sources).card at hc
  rw [Finset.card_product, Finset.card_range] at hc
  exact hc

/-- Without unbounded initial prime rows, each odd-triple progression has arbitrarily high
visits followed immediately by any prescribed number of strict descents. -/
theorem odd_triple_progression_descending_runs {L k M : ℕ} (hk : Odd k) (h3 : 3 ∣ k)
    (hM : 0 < M) (hL : ¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ L < r ∧
      ∀ j : ℕ, 0 < j → j ≤ L → ∃ i, 1 ≤ i ∧ a i = j*r) (B H : ℕ) :
    ∃ t > B, ∃ n, (terms n).getLastD 0 = k+6*M*t ∧
      ∀ j < H, next (terms (n+j)) < (terms (n+j)).getLastD 0 := by
  classical
  let w := 6*M
  have hw : 0 < w := by dsimp [w]; omega
  let C := max L 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_sqrt_primeCounting_lt 2 (4*w*H*C.factorial) (4*w*H*(C+1)))
  have dense := prime_grids_or_dense_odd_triple_intervals.resolve_left (fun hg => hL (hg L))
  obtain ⟨u, hu, hm⟩ := dense (4*w) (N+k+w*(B+3)+10)
  have huN : N ≤ u := by omega
  have huB : k+w*B < u := by
    have hprod : w*(B+3) = w*B+3*w := by ring
    omega
  have huw : 2*w < u := by
    have hprod : w*(B+3) = w*B+3*w := by ring
    omega
  let holes := (Finset.Icc u (2*u)).filter
    (fun z => Odd z ∧ 3 ∣ z ∧ ¬ ∃ i, 1 ≤ i ∧ a i = z)
  let spoiled := (Finset.Icc u (2*u)).filter (fun z => ∃ n, (terms n).getLastD 0 = z ∧
    ∃ d < H, (terms (n+d)).getLastD 0 ≤ next (terms (n+d)))
  change 4*w*holes.card < u at hm
  have hs0 := card_starts_with_ascent_within_steps spoiled (2*u) H (by
    intro z hz
    obtain ⟨hI, hbad⟩ := Finset.mem_filter.mp (show z ∈ spoiled from hz)
    exact ⟨(Finset.mem_Icc.mp hI).2, hbad⟩)
  let sources := (Finset.Icc 2 (2*u)).filter
    (fun x => ∃ n, (terms n).getLastD 0 = x ∧ x < next (terms n))
  have hsc := sparse_ascent_sources (X := 2*u) hL sources (by
    intro x hx
    obtain ⟨hI, hsrc⟩ := Finset.mem_filter.mp (show x ∈ sources from hx)
    exact ⟨(Finset.mem_Icc.mp hI).2, hsrc⟩)
  change spoiled.card ≤ H*sources.card at hs0
  change sources.card ≤ C.factorial*((2*u).sqrt+1)+(C+1)*(2*u).primeCounting at hsc
  have hs : 4*w*spoiled.card < u := by
    calc 4*w*spoiled.card ≤ 4*w*(H*(C.factorial*((2*u).sqrt+1)+(C+1)*(2*u).primeCounting)) :=
          Nat.mul_le_mul_left _ (hs0.trans (Nat.mul_le_mul_left H hsc))
         _ ≤ (4*w*H*C.factorial)*((2*u).sqrt+1)+(4*w*H*(C+1))*((2*u).primeCounting+1) := by
           nlinarith only [Nat.zero_le (4*w*H*(C+1))]
         _ < u := hN u huN
  let bad := holes ∪ spoiled
  have hbcard : bad.card ≤ holes.card+spoiled.card := Finset.card_union_le _ _
  have hbudget : w*bad.card+w ≤ u := by
    have hmul := Nat.mul_le_mul_left w hbcard
    nlinarith only [hm, hs, huw, hmul]
  let t0 := (u-k)/w+1
  let base := k+w*t0
  have hrem := Nat.mod_lt (u-k) hw
  have hsplit := Nat.mod_add_div (u-k) w
  have hbase : u < base ∧ base ≤ u+w := by
    dsimp only [base, t0]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have htB : B < t0 := by
    by_contra! h
    have hx := Nat.mul_le_mul_left w h
    have hstart : u < k+w*t0 := hbase.1
    omega
  let f (i : ℕ) := base+w*i
  have hform (i : ℕ) : f i = k+6*M*(t0+i) := by dsimp [f,base,w]; ring
  by_contra hnone
  have hcard : (Finset.range (bad.card+1)).card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hi' : i ≤ bad.card := by have := Finset.mem_range.mp hi; omega
      have hwi := Nat.mul_le_mul_left w hi'
      have hI : f i ∈ Finset.Icc u (2*u) := by
        apply Finset.mem_Icc.mpr
        dsimp only [f]
        omega
      by_cases hocc : ∃ j, 1 ≤ j ∧ a j = f i
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_filter.mpr
        obtain ⟨n, hn⟩ := index_of_occurrence (show 1 < f i by dsimp only [f]; omega) hocc
        refine ⟨hI, n, hn, ?_⟩
        by_contra! hgood
        exact hnone ⟨t0+i, by omega, n, hn.trans (hform i), hgood⟩
      · apply Finset.mem_union.mpr
        left
        refine Finset.mem_filter.mpr ⟨hI, ?_, ?_, hocc⟩
        · obtain ⟨s, hs⟩ := hk
          rw [hform i, hs]
          exact ⟨s+3*M*(t0+i), by ring⟩
        · rw [hform i]
          exact dvd_add h3 (((by decide : 3 ∣ 6).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
    · intro i _ j _ hij
      have he : w*i = w*j := by
        change base+w*i = base+w*j at hij
        omega
      exact Nat.eq_of_mul_eq_mul_left hw he
  rw [Finset.card_range] at hcard
  omega

/-- From an even term above an unused positive even value, every step down
    to that value is an immediate decrement by two. -/
theorem even_run_to_missing_even {n u v : ℕ} (hu : 0 < u) (huv : u < v)
    (hx : (terms n).getLastD 0 = 2*v) (hf : 2*u ∉ terms n) :
    ∀ j ≤ v-u, (terms (n+j)).getLastD 0 = 2*(v-j) := by
  have step (j : ℕ) (hj : j ≤ v-u) :
      (terms (n+j)).getLastD 0 = 2*(v-j) ∧ (j < v-u → 2*u ∉ terms (n+j)) := by
    induction j with
    | zero => exact ⟨by simpa using hx, fun _ => by simpa using hf⟩
    | succ j ih =>
      obtain ⟨hcur, hmiss⟩ := ih (by omega)
      have hm := hmiss (by omega)
      have hpred : 2*(v-(j+1)) ∉ terms (n+j) := by
        intro hp
        by_cases heq : u = v-(j+1)
        · exact hm (heq ▸ hp)
        obtain ⟨c, hc, _, hcb⟩ := even_gap_current hu (by omega : u < v-(j+1)) hp hm
        omega
      have hnext := next_even_pred (by omega : 0 < v-(j+1))
        (by omega : (terms (n+j)).getLastD 0 = 2*(v-(j+1)+1)) hpred
      refine ⟨?_, ?_⟩
      · rw [show n+j.succ = (n+j)+1 by omega, terms, List.getLastD_concat]
        exact hnext
      · intro hlt hused
        rw [show n+j.succ = (n+j)+1 by omega] at hused
        rcases List.mem_append.mp hused with h | h
        · exact hm h
        · have := (List.mem_singleton.mp h).trans hnext
          omega
  exact fun j hj => (step j hj).1

/-- A sufficiently large passage 2p,p,3p yields H consecutive downward
    even steps, starting no later than the position of 3p-3. -/
theorem even_run_of_double_prime_pulse {n p H : ℕ} (hp : p.Prime) (hlarge : 4*H+12 ≤ p)
    (hdouble : (terms n).getLastD 0 = 2*p) (hprime : next (terms n) = p)
    (htriple : next (terms (n+1)) = 3*p) :
    ∃ i, 1 ≤ i ∧ i ≤ n+5 ∧ ∀ j < H, Even (a (i+j)) ∧ a (i+j) = a (i+j+1)+2 ∧
      2*p ≤ a (i+j) ∧ a (i+j) ≤ 3*p := by
  have run {m u v : ℕ} (hidx : m ≤ n+3) (hu : 0 < u) (huv : u < v) (hlen : H ≤ v-u)
      (hlo : p ≤ u) (hhi : 2*v ≤ 3*p) (hx : (terms m).getLastD 0 = 2*v) (hf : 2*u ∉ terms m) :
      ∃ i, 1 ≤ i ∧ i ≤ n+5 ∧ ∀ j < H, Even (a (i+j)) ∧ a (i+j) = a (i+j+1)+2 ∧
        2*p ≤ a (i+j) ∧ a (i+j) ≤ 3*p := by
    have hseg := even_run_to_missing_even hu huv hx hf
    have hterm (j : ℕ) (hj : j ≤ H) : a (m+2+j) = 2*(v-j) := by
      rw [show m+2+j = (m+j)+2 by omega, a_add_two_eq_last]
      exact hseg j (hj.trans hlen)
    refine ⟨m+2, by omega, by omega, fun j hj => ?_⟩
    have hy := hterm j hj.le
    have hy' : a (m+2+j+1) = 2*(v-(j+1)) := by
      simpa only [Nat.add_assoc] using hterm (j+1) (by omega)
    exact ⟨⟨v-j, by omega⟩, by omega, by omega, by omega⟩
  obtain ⟨hn, hmax⟩ := even_record_after_double_prime_pulse hp (by omega) hdouble hprime htriple
  by_cases hhigh : ∃ v, p+H < v ∧ 2*v ∈ terms n
  · obtain ⟨v, hv, hm⟩ := hhigh
    obtain ⟨m, hmn, hx⟩ := (mem_history_index hm).resolve_left (by omega)
    have hhi := hmax _ (mem_history_mono (by omega : n ≤ n+2) hm) ⟨v, by omega⟩
    apply run (by omega : m ≤ n+3) (by omega : 0 < p) (by omega : p < v) (by omega)
      le_rfl (by omega) hx
    intro hf
    obtain ⟨l, hlm, hl⟩ := (mem_history_index hf).resolve_left (by omega)
    have hln := last_injective (hl.trans hdouble.symm)
    have hmn' : m = n := by omega
    rw [hmn'] at hx
    have := hx.symm.trans hdouble
    omega
  · obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
    have hlast : (terms (n+3)).getLastD 0 = 2*(3*b) := by
      simpa only [terms, List.getLastD_concat] using (hn.trans (by omega))
    apply run le_rfl (by omega : 0 < p+H+1) (by omega : p+H+1 < 3*b) (by omega)
      (by omega) (by omega) hlast
    intro hused
    rcases List.mem_append.mp hused with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hhigh ⟨p+H+1, by omega, h⟩
        · have := (List.mem_singleton.mp h).trans hprime
          omega
      · have := (List.mem_singleton.mp h).trans htriple
        omega
    · have := (List.mem_singleton.mp h).trans hn
      omega

/-- If prime/quintuple pairs are bounded, each missing large multiple of three
forces a long consecutive run of even terms in its own numerical range. -/
theorem even_run_near_large_missing_triple
    (hbounded : ¬ ∀ B : ℕ, ∃ p > B, p.Prime ∧ (∃ i, 1 ≤ i ∧ a i = p) ∧
      ∃ j, 1 ≤ j ∧ a j = 5*p) :
    ∃ K : ℕ, ∀ z ≥ K, 3 ∣ z → (¬ ∃ t, 1 ≤ t ∧ a t = z) →
      ∀ H : ℕ, 12*H+36 ≤ z →
      ∃ i, 1 ≤ i ∧ ∀ j < H, Even (a (i+j)) ∧ a (i+j) = a (i+j+1)+2 ∧
        2*z < 3*a (i+j) ∧ a (i+j) ≤ 3*z := by
  obtain ⟨K, force⟩ := large_missing_triple_forces_double_pulse hbounded
  refine ⟨K, ?_⟩
  intro z hz hd hmiss H hH
  obtain ⟨p, hlo, hhi, hp, n, hx, hprime, htr⟩ := force z hz hd hmiss
  obtain ⟨i, hi, _, hrun⟩ := even_run_of_double_prime_pulse hp (by omega : 4*H+12 ≤ p)
    hx hprime htr
  refine ⟨i, hi, ?_⟩
  intro j hj
  obtain ⟨he, hstep, hl, hh⟩ := hrun j hj
  exact ⟨he, hstep, by omega, by omega⟩

/-- While a target is absent, each descent must visit one of its allowed
exit values. Distinct starts consume distinct exits if a later start cannot
be an interior odd value of an earlier descent. -/
theorem odd_target_of_more_separated_starts_than_exits {k : ℕ} (hk : 1 < k)
    (starts exits : Finset ℕ) (inside : ℕ → Finset ℕ)
    (hstart : ∀ b ∈ starts, (terms b).getLastD 0 ∈ inside b ∧
      ∀ z, 0 < z → z < (terms b).getLastD 0 → Even z → z ∈ terms b)
    (hsep : ∀ b ∈ starts, ∀ c ∈ starts, b < c →
      Even ((terms c).getLastD 0) ∨ (terms c).getLastD 0 ∉ inside b)
    (hcomp : ∀ b ∈ starts, ∀ x ∈ inside b, k < x ∧ 1 < x.gcd k)
    (hcover : ∀ b ∈ starts, ∀ x ∈ inside b, ∀ y, k < y → y < x →
      Odd y → 1 < y.gcd x → y ∈ terms b ∨ y ∈ inside b ∨ y ∈ exits)
    (hcard : exits.card < starts.card) : ∃ i, 1 ≤ i ∧ a i = k := by
  classical
  by_contra hmiss
  let f (n : ℕ) := (terms n).getLastD 0
  have step (n : ℕ) : f (n+1) = next (terms n) := by simp only [f, terms, List.getLastD_concat]
  have leave (b : ℕ) (hb : b ∈ starts) :
      ∃ t, b < t ∧ f t ∈ exits ∧ ∀ l, b < l → l < t → Odd (f l) ∧ f l ∈ inside b := by
    have travel (x : ℕ) (s : ℕ) (hs : b ≤ s) (hx : f s = x)
        (hin : x ∈ inside b) (hbound : x ≤ f b) :
        ∃ t, s < t ∧ f t ∈ exits ∧ ∀ l, s < l → l < t → Odd (f l) ∧ f l ∈ inside b := by
      induction x using Nat.strong_induction_on generalizing s with
      | h x ih =>
        obtain ⟨hkx, hgc⟩ := hcomp b hb x hin
        have hf : k ∉ terms s := fun hm => hmiss (occurs_of_mem hm)
        have hgc' : 1 < k.gcd x := by simpa only [Nat.gcd_comm k x] using hgc
        have hc : k ∈ below (terms s) := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (show k < f s by rwa [hx]), by omega, hf,
            (show 1 < k.gcd (f s) by rwa [hx])⟩
        let y := next (terms s)
        have hy : y = (below (terms s)).sup id := by
          simp only [y, next, if_pos (show (below (terms s)).Nonempty from ⟨_, hc⟩)]
        have hyb : y ∈ below (terms s) := hy ▸ (by simpa using Finset.sup_mem_of_nonempty (f := id) ⟨_,hc⟩)
        obtain ⟨hlo, hypos, hyfresh, hycomp⟩ := Finset.mem_filter.mp hyb
        have hyx : y < x := hx ▸ Finset.mem_range.mp hlo
        have hky : k ≤ y := hy ▸ Finset.le_sup (f := id) hc
        have hyk : k < y := lt_of_le_of_ne hky (fun h => hmiss (occurs_of_mem (n := s+1)
          (h ▸ (List.mem_append_right _ (List.mem_singleton.mpr (rfl : y = next (terms s)))))))
        have hfnew : y ∉ terms b := fun h => hyfresh (mem_history_mono hs h)
        have hodd : Odd y := Nat.not_even_iff_odd.mp (fun he =>
          hfnew ((hstart b hb).2 y hypos (hyx.trans_le hbound) he))
        rcases hcover b hb x hin y hyk hyx hodd (hx ▸ hycomp) with hused | hinside | hexit
        · exact (hfnew hused).elim
        · obtain ⟨t, ht, hmem, hpath⟩ := ih y hyx (s+1) (by omega) (step s)
            hinside (hyx.le.trans hbound)
          refine ⟨t, by omega, hmem, fun l hsl hlt => ?_⟩
          rcases (show s+1 ≤ l by omega).eq_or_lt with he | hl
          · exact he ▸ ⟨step s ▸ hodd, step s ▸ hinside⟩
          · exact hpath l hl hlt
        · exact ⟨s+1, by omega, step s ▸ hexit, fun l hsl hlt => by omega⟩
    exact travel _ b le_rfl rfl (hstart b hb).1 le_rfl
  choose! t ht hval hpath using leave
  have distinct {b c : ℕ} (hb : b ∈ starts) (hc : c ∈ starts) (hbc : b < c) : t b ≠ t c := by
    intro heq
    obtain ⟨hodd, hin⟩ := hpath b hb c hbc (by have := ht c hc; omega)
    exact (hsep b hb c hc hbc).elim (Nat.not_even_iff_odd.mpr hodd) (fun h => h hin)
  have hinj : Set.InjOn (fun b => f (t b)) (↑starts : Set ℕ) := by
    intro b hb c hc heq
    have htime : t b = t c := last_injective heq
    rcases lt_trichotomy b c with hl | he | hr
    · exact (distinct hb hc hl htime).elim
    · exact he
    · exact (distinct hc hb hr htime.symm).elim
  exact hcard.not_ge (Finset.card_le_card_of_injOn _ (fun b hb => hval b hb) hinj)

/-- Distinct even starts satisfy the separation condition automatically. -/
theorem odd_target_of_more_even_starts_than_exits {k : ℕ} (hk : 1 < k)
    (starts exits : Finset ℕ) (inside : ℕ → Finset ℕ)
    (hstart : ∀ b ∈ starts, Even ((terms b).getLastD 0) ∧
      (terms b).getLastD 0 ∈ inside b ∧
      ∀ z, 0 < z → z < (terms b).getLastD 0 → Even z → z ∈ terms b)
    (hcomp : ∀ b ∈ starts, ∀ x ∈ inside b, k < x ∧ 1 < x.gcd k)
    (hcover : ∀ b ∈ starts, ∀ x ∈ inside b, ∀ y, k < y → y < x →
      Odd y → 1 < y.gcd x → y ∈ terms b ∨ y ∈ inside b ∨ y ∈ exits)
    (hcard : exits.card < starts.card) : ∃ i, 1 ≤ i ∧ a i = k :=
  odd_target_of_more_separated_starts_than_exits hk starts exits inside
    (fun b hb => (hstart b hb).2) (fun _ _ c hc _ => .inl (hstart c hc).1) hcomp hcover hcard

/-- If an odd k is missing, some arbitrarily high odd multiples of k have
controlled short exits. A short step must keep a prime divisor of 3k. A
long step has already exhausted all multiples of k in the prescribed band. -/
theorem controlled_exits_at_multiples_of_missing_odd {k : ℕ} (hk : 1 < k) (ho : Odd k)
    (hmiss : ¬ ∃ i, 1 ≤ i ∧ a i = k) (B D : ℕ) :
    ∃ n x, B < x ∧ Odd x ∧ k ∣ x ∧ (terms n).getLastD 0 = x ∧
      let y := next (terms n)
      k < y ∧ y < x ∧
        ((x ≤ y+D ∧ ∃ r : ℕ, r.Prime ∧ r ≤ D ∧ r ∣ 3*k ∧ r ∣ y) ∨
         (y+D < x ∧ ∀ z, 0 < z → k ∣ z → z ≤ x → x ≤ z+D → z ∈ terms n)) := by
  have hp : 0 < k*D.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  obtain ⟨t, ht, i, hi, ha⟩ := odd_triple_progression_occurs (3*k) (k*D.factorial) (B+k)
    ((by decide : Odd (3 : ℕ)).mul ho) (dvd_mul_right _ _) hp
  let c := 1+2*D.factorial*t
  let x := (3*k)*c
  have hval : a i = x := ha.trans (by dsimp only [x,c]; ring)
  have hb : B < x ∧ k < x := by
    have hle := Nat.le_mul_of_pos_left t (show 0 < 6*(k*D.factorial) by omega)
    have he : x = 3*k+6*(k*D.factorial)*t := hval.symm.trans ha
    omega
  have hodd : Odd x := ((by decide : Odd (3 : ℕ)).mul ho).mul
    (show Odd c from ⟨D.factorial*t, by dsimp [c]; ring⟩)
  have hkx : k ∣ x := (dvd_mul_left k 3).trans (dvd_mul_right _ _)
  obtain ⟨n, hn⟩ := index_of_occurrence (show 1 < x by omega) ⟨i, hi, hval⟩
  let y := next (terms n)
  have hc : k ∈ below (terms n) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hn ▸ hb.2), by omega, fun h => hmiss (occurs_of_mem h),
      hn ▸ (by simpa [Nat.gcd_eq_left hkx] using hk : 1 < k.gcd x)⟩
  have hsup : y = (below (terms n)).sup id := by
    simp only [y,next,if_pos (show (below (terms n)).Nonempty from ⟨_,hc⟩)]
  have hym : y ∈ below (terms n) := hsup ▸ (by simpa using Finset.sup_mem_of_nonempty (f := id) ⟨_,hc⟩)
  have hyx : y < x := hn ▸ Finset.mem_range.mp (Finset.mem_filter.mp hym).1
  have hyk : k < y := lt_of_le_of_ne (hsup ▸ Finset.le_sup (f := id) hc) (fun h =>
    hmiss (occurs_of_mem (n := n+1) (List.mem_append_right _ (List.mem_singleton.mpr h))))
  refine ⟨n, x, hb.1, hodd, hkx, hn, hyk, hyx, ?_⟩
  by_cases hshort : x ≤ y+D
  · have hg : 1 < y.gcd x := hn ▸ (Finset.mem_filter.mp hym).2.2.2
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hrx := hd.trans (Nat.gcd_dvd_right _ _)
    have hry := hd.trans (Nat.gcd_dvd_left _ _)
    have hD : r ≤ D := (Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) (Nat.dvd_sub hrx hry)).trans (by omega)
    refine .inl ⟨hshort, r, hr, hD, (hr.dvd_mul.mp hrx).resolve_right ?_, hry⟩
    intro hrc
    have hdf := Nat.dvd_factorial hr.pos hD
    have hmul : r ∣ 2*D.factorial*t := (dvd_mul_of_dvd_right hdf 2).trans (dvd_mul_right _ _)
    exact hr.not_dvd_one (by simpa only [c, Nat.add_sub_cancel] using Nat.dvd_sub hrc hmul)
  · refine .inr ⟨by omega, ?_⟩
    intro z hz hd hzx hnear
    have hg := hk.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hz) (Nat.dvd_gcd hd hkx))
    have hm := mem_of_downward_step n z hz (hn ▸ hg) (show y ≤ z by omega) (hn ▸ hzx)
    exact (List.mem_append.mp hm).resolve_right (fun h => by have := List.mem_singleton.mp h; omega)

/-- In the finite set S, every competing odd descent above k stays in S
    or reaches the single value w. -/
private def SingleOddDescentExit (k b w : ℕ) : Prop :=
  ∃ S : Finset ℕ, b ∈ S ∧ (∀ t ∈ S, 1 < k.gcd t) ∧
    ∀ t ∈ S, ∀ y ∈ Finset.Ioo k t, Odd y → 1 < y.gcd t → y = w ∨ y ∈ S

/-- Specialize the general counting theorem to two record bases and one possible exit. -/
private theorem target_from_two_record_exits {k w R T : ℕ} (hk : 0 < k)
    (hR : WasEvenRecord R) (hT : WasEvenRecord T) (hne : R ≠ T)
    (hr : 0 < R) (ht : 0 < T) (hkR : k < R+2) (hkT : k < T+2)
    (hcR : SingleOddDescentExit k (R+2) w) (hcT : SingleOddDescentExit k (T+2) w) :
    ∃ j, 1 ≤ j ∧ a j = k := by
  classical
  obtain ⟨hRe, _, hRm, hRmax⟩ := hR
  obtain ⟨hTe, _, hTm, hTmax⟩ := hT
  obtain ⟨n, _, hn, hnfull⟩ := after_even_record hr hRe hRm hRmax
  obtain ⟨m, _, hm, hmfull⟩ := after_even_record ht hTe hTm hTmax
  obtain ⟨S, hS, hSc, hSe⟩ := hcR
  obtain ⟨U, hU, hUc, hUe⟩ := hcT
  have hnm : n ≠ m := by intro h; rw [h, hm] at hn; omega
  let inside (b : ℕ) := (if b = n then S else U).filter (k < ·)
  have hS' : inside n = S.filter (k < ·) := by simp [inside]
  have hU' : inside m = U.filter (k < ·) := by simp [inside, hnm.symm]
  have hk1 := (hSc (R+2) hS).trans_le (Nat.gcd_le_left (R+2) hk)
  apply odd_target_of_more_even_starts_than_exits hk1 {n, m} {w} inside
  · intro b hb
    rcases (show b = n ∨ b = m by simpa using hb) with rfl | rfl
    · rw [hn, hS']
      exact ⟨hRe.add (by decide : Even (2 : ℕ)), Finset.mem_filter.mpr ⟨hS, hkR⟩, hnfull⟩
    · rw [hm, hU']
      exact ⟨hTe.add (by decide : Even (2 : ℕ)), Finset.mem_filter.mpr ⟨hU, hkT⟩, hmfull⟩
  · intro b hb x hx
    rcases (show b = n ∨ b = m by simpa using hb) with rfl | rfl
    · obtain ⟨hs, hl⟩ := Finset.mem_filter.mp (hS' ▸ hx)
      exact ⟨hl, by simpa only [Nat.gcd_comm] using hSc x hs⟩
    · obtain ⟨hu, hl⟩ := Finset.mem_filter.mp (hU' ▸ hx)
      exact ⟨hl, by simpa only [Nat.gcd_comm] using hUc x hu⟩
  · intro b hb x hx y hky hyx hyo hyg
    right
    rcases (show b = n ∨ b = m by simpa using hb) with rfl | rfl
    · rw [hS'] at hx ⊢
      exact (hSe x (Finset.mem_filter.mp hx).1 y (Finset.mem_Ioo.mpr ⟨hky, hyx⟩) hyo hyg).symm.imp
        (fun h => Finset.mem_filter.mpr ⟨h, hky⟩) Finset.mem_singleton.mpr
    · rw [hU'] at hx ⊢
      exact (hUe x (Finset.mem_filter.mp hx).1 y (Finset.mem_Ioo.mpr ⟨hky, hyx⟩) hyo hyg).symm.imp
        (fun h => Finset.mem_filter.mpr ⟨h, hky⟩) Finset.mem_singleton.mpr
  · simp [hnm]

private theorem small_prime_at_odd_descent {t y : ℕ} (hyt : y < t) (hyo : Odd y)
    (hg : 1 < y.gcd t) : ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≤ t-y ∧ r ∣ t ∧ r ∣ y := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : y.gcd t ≠ 1)
  have hry := hd.trans (Nat.gcd_dvd_left y t)
  have hrt := hd.trans (Nat.gcd_dvd_right y t)
  exact ⟨r, hr, hyo.of_dvd_nat hry, Nat.le_of_dvd (Nat.sub_pos_of_lt hyt) (Nat.dvd_sub hrt hry), hrt, hry⟩

set_option maxHeartbeats 650000 in
/-- If the two indicated even records are attained, the odd target k is
    forced, although either base alone can have the competitor k+4. -/
theorem odd_multiple_of_thirty_five_from_two_records {k : ℕ} (hko : Odd k) (h35 : 35 ∣ k)
    (h13 : ¬13 ∣ k+15) (hR : WasEvenRecord (k+5)) (hT : WasEvenRecord (k+13)) :
    ∃ j, 1 ≤ j ∧ a j = k := by
  obtain ⟨a, ha⟩ := hko
  have h5 : 5 ∣ k := (by decide : 5 ∣ 35).trans h35
  have h7 : 7 ∣ k := (by decide : 7 ∣ 35).trans h35
  have compat (d : ℕ) (hd : 1 < d) (dv : d ∣ k) (t : ℕ) (hdt : d ∣ t) : 1 < k.gcd t :=
    hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left t (by omega : 0 < k)) (Nat.dvd_gcd dv hdt))
  apply target_from_two_record_exits (w := k+4) (by omega) hR hT (by omega) (by omega) (by omega)
    (by omega) (by omega)
  · change SingleOddDescentExit k (k+7) (k+4)
    refine ⟨{k+7}, by simp, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_singleton] at ht
      exact ht ▸ compat 7 (by decide) h7 (k+7) (by omega)
    · intro t ht y hy hyo hg
      have ht' := Finset.mem_singleton.mp ht
      obtain ⟨hl, hh⟩ := Finset.mem_Ioo.mp hy
      obtain ⟨r, hp, _, hr, hrt, hry⟩ := small_prime_at_odd_descent hh hyo hg
      obtain ⟨v, hv⟩ := hyo
      left
      have hmax : r ≤ 6 := by omega
      interval_cases r <;> norm_num at hp <;> omega
  · change SingleOddDescentExit k (k+15) (k+4)
    let S : Finset ℕ := {k+15, k+10} ∪ (if 3 ∣ k then {k+6, k+12} else ∅)
    have memS {t : ℕ} : t ∈ S ↔ t = k+15 ∨ t = k+10 ∨ (3 ∣ k ∧ (t = k+6 ∨ t = k+12)) := by
      by_cases h : 3 ∣ k
      · simp [S, h]
        tauto
      · simp [S, h]
    refine ⟨S, memS.mpr (.inl rfl), ?_, ?_⟩
    · intro t ht
      rcases memS.mp ht with rfl | rfl | ⟨h3, h | h⟩
      · exact compat 5 (by decide) h5 _ (by omega)
      · exact compat 5 (by decide) h5 _ (by omega)
      · exact compat 3 (by decide) h3 _ (by omega)
      · exact compat 3 (by decide) h3 _ (by omega)
    · intro t ht y hy hyo hg
      obtain ⟨hl, hh⟩ := Finset.mem_Ioo.mp hy
      obtain ⟨r, hp, hro, hr, hrt, hry⟩ := small_prime_at_odd_descent hh hyo hg
      obtain ⟨v, hv⟩ := hyo
      rw [memS]
      have hcases := memS.mp ht
      have hmax : r ≤ 14 := by omega
      have table : ∀ d ∈ ({6, 10, 12, 15} : Finset ℕ), ∀ c ∈ Finset.Ioo 0 d,
          ∀ q ∈ Finset.Icc 2 14, Even c → q.Prime → Odd q → q ∣ d-c →
            c = 4 ∨ c = 10 ∨ ((c = 6 ∨ c = 12) ∧ q = 3 ∧ 3 ∣ d) ∨
            (d = 15 ∧ q = 13) ∨ (d = 15 ∧ q = 7) ∨ (d = 12 ∧ q = 5) := by decide
      have hdset : t-k ∈ ({6, 10, 12, 15} : Finset ℕ) := by simpa using (show
          t-k = 6 ∨ t-k = 10 ∨ t-k = 12 ∨ t-k = 15 by omega)
      have hce : Even (y-k) := ⟨v-a, by omega⟩
      have hdiff : r ∣ (t-k)-(y-k) :=
        (show t-y = (t-k)-(y-k) by omega) ▸ Nat.dvd_sub hrt hry
      have hres := table (t-k) hdset (y-k) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        r (Finset.mem_Icc.mpr ⟨hp.two_le, hmax⟩) hce hp hro hdiff
      have hy_eq {c : ℕ} (h : y-k = c) : y = k+c := (Nat.add_sub_of_le hl.le).symm.trans (congrArg (k+·) h)
      rcases hres with h | h | ⟨h, hq, h3⟩ | ⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩
      · exact .inl (hy_eq h)
      · exact .inr (.inr (.inl (hy_eq h)))
      · have h3t : 3 ∣ t := hq ▸ hrt
        have h3k : 3 ∣ k := by
          simpa only [Nat.sub_sub_self (hl.trans hh).le] using Nat.dvd_sub h3t h3
        exact .inr (.inr (.inr ⟨h3k, h.imp hy_eq hy_eq⟩))
      · have htk : t = k+15 := (Nat.add_sub_of_le (hl.trans hh).le).symm.trans (congrArg (k+·) h)
        exact (h13 (htk ▸ hq ▸ hrt)).elim
      · have hbad : 7 ∣ 15 := h ▸ Nat.dvd_sub (show 7 ∣ t from hq ▸ hrt) h7
        exact ((by decide : ¬7 ∣ 15) hbad).elim
      · have hbad : 5 ∣ 12 := h ▸ Nat.dvd_sub (show 5 ∣ t from hq ▸ hrt) h5
        exact ((by decide : ¬5 ∣ 12) hbad).elim

/-- The observed record values 68 and 94 have bases 70 and 96. For k=63,
    each has just one possible exit, namely 65. -/
theorem sixty_three_from_records_68_and_94 (hR : WasEvenRecord 68) (hT : WasEvenRecord 94) :
    ∃ j, 1 ≤ j ∧ a j = 63 := by
  apply target_from_two_record_exits (w := 65) (by decide) hR hT (by decide) (by decide)
    (by decide) (by decide) (by decide)
  · exact ⟨{70}, by decide, by decide, by decide⟩
  · exact ⟨{96, 69, 75, 81, 87, 93}, by decide, by decide, by decide⟩

private def recordStepCheck (L : List ℕ) (y : ℕ) : Bool :=
  if (below L).Nonempty then decide ((below L).sup id = y)
  else decide (L.getLastD 0 < y ∧ y ∉ L ∧ 1 < y.gcd (L.getLastD 0) ∧
    ∀ k ∈ Finset.range y, ¬(L.getLastD 0 < k ∧ k ∉ L ∧ 1 < k.gcd (L.getLastD 0)))

private theorem recordStepCheck_sound {L : List ℕ} {y : ℕ}
    (h : recordStepCheck L y = true) : next L = y := by
  unfold recordStepCheck at h
  unfold next
  split_ifs at h ⊢ with hb
  · exact of_decide_eq_true h
  · obtain ⟨hy, hf, hg, hmin⟩ := of_decide_eq_true h
    let S := {k : ℕ | L.getLastD 0 < k ∧ k ∉ L ∧ 1 < k.gcd (L.getLastD 0)}
    have hm : y ∈ S := ⟨hy, hf, hg⟩
    exact le_antisymm (Nat.sInf_le hm) (le_of_not_gt fun hlt =>
      hmin _ (Finset.mem_range.mpr hlt) (Nat.sInf_mem ⟨y, hm⟩))

private def recordTraceCheck (L : List ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => recordStepCheck L y && recordTraceCheck (L ++ [y]) ys

private theorem recordTraceCheck_sound {n : ℕ} {L : List ℕ} (hL : terms n = L)
    (ys : List ℕ) (h : recordTraceCheck L ys = true) : terms (n + ys.length) = L ++ ys := by
  induction ys generalizing n L with
  | nil => simpa using hL
  | cons y ys ih =>
    obtain ⟨hstep, htail⟩ := Bool.and_eq_true_iff.mp h
    have hnew : terms (n+1) = L ++ [y] := by rw [terms, hL, recordStepCheck_sound hstep]
    simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1,
      List.append_assoc, List.singleton_append] using ih hnew htail

private def recordPrefix75 : List ℕ :=
  [1,2,4,6,3,9,12,10,8,14,7,21,18,16,20,15,5,25,30,28,
    26,24,22,11,33,27,36,34,32,38,19,57,54,52,50,48,46,44,42,40,35,45,
    39,13,65,60,58,56,49,63,51,17,68,66,64,62,31,93,90,88,86,84,82,80,78,76,74,72,70,
    55,75,69,23,92,94]

set_option maxRecDepth 8192 in
private theorem recordPrefix75_eq : terms 73 = recordPrefix75 :=
  recordTraceCheck_sound (n := 0) rfl (recordPrefix75.drop 2) (by decide)

private theorem take_terms_of_le {i n : ℕ} (hle : i ≤ n) :
    (terms n).take (i+2) = terms i := by
  induction n, hle using Nat.le_induction with
  | base => simp [← history_length]
  | succ n h ih =>
    rw [terms, List.take_append_of_le_length (by rw [history_length]; omega)]
    exact ih

/-- The true prefixes ending at indices 53 and 75 certify the even records 68 and 94. -/
private theorem certified_even_records_68_94 : WasEvenRecord 68 ∧ WasEvenRecord 94 := by
  constructor
  · refine ⟨by decide, 51, ?_⟩
    rw [← take_terms_of_le (show 51 ≤ 73 by decide), recordPrefix75_eq]
    decide
  · refine ⟨by decide, 73, ?_⟩
    rw [recordPrefix75_eq]
    decide

/-- The verified prefix covers every positive value below 29. -/
theorem occurs_below_twenty_nine {k : ℕ} (hk : 0 < k) (hsmall : k < 29) :
    ∃ j, 1 ≤ j ∧ a j = k := by
  have covered : ∀ v ∈ Finset.Icc 1 28, v ∈ recordPrefix75 := by decide
  exact occurs_of_mem (n := 73) (recordPrefix75_eq ▸ covered k (Finset.mem_Icc.mpr ⟨hk, by omega⟩))

/-- The two record bases 70 and 96 force 63 in the original sequence. -/
theorem sixty_three_occurs : ∃ j, 1 ≤ j ∧ a j = 63 :=
  sixty_three_from_records_68_and_94 certified_even_records_68_94.1 certified_even_records_68_94.2

private theorem small_certified_prefix (i : ℕ) (hi : i ≤ 73) :
    terms i = recordPrefix75.take (i+2) := by
  rw [← recordPrefix75_eq, take_terms_of_le hi]

/-- Before the double of a number up to 12, every earlier even is below
    its triple minus 3, with the three indicated exceptions. -/
theorem small_double_time {n p : ℕ} (hp : 1 ≤ p) (hmax : p ≤ 12)
    (h4 : p ≠ 4) (h5 : p ≠ 5) (h11 : p ≠ 11) (hx : next (terms n) = 2*p) :
    ∀ v ∈ terms n, Even v → v < 3*p-3 := by
  have hm : ∀ q ∈ Finset.Icc 1 12, 2*q ∈ recordPrefix75.take 28 := by decide
  have hmem : 2*p ∈ terms 26 := by
    rw [small_certified_prefix 26 (by decide)]
    exact hm p (Finset.mem_Icc.mpr ⟨hp, hmax⟩)
  have hn : n < 26 := lt_of_not_ge fun h =>
    (next_fresh (history_wellformed n).1).2 (hx ▸ mem_history_mono h hmem)
  have table : ∀ i ∈ Finset.range 26, ∀ q ∈ Finset.Icc 1 12,
      q ≠ 4 → q ≠ 5 → q ≠ 11 → (recordPrefix75.take (i+3)).getLastD 0 = 2*q →
      ∀ v ∈ recordPrefix75.take (i+2), Even v → v < 3*q-3 := by decide
  have hcur : (terms (n+1)).getLastD 0 = 2*p := by
    simpa only [terms, List.getLastD_concat] using hx
  rw [small_certified_prefix (n+1) (by omega)] at hcur
  rw [small_certified_prefix n (by omega)]
  exact table n (Finset.mem_range.mpr hn) p (Finset.mem_Icc.mpr ⟨hp, hmax⟩) h4 h5 h11 hcur

private theorem next_is_last_next_prefix (n : ℕ) :
    next (terms n) = (terms (n+1)).getLastD 0 := by simp only [terms, List.getLastD_concat]

private theorem two_or_five_has_no_double_pulse {n p : ℕ} (hs : p = 2 ∨ p = 5)
    (hx : (terms n).getLastD 0 = 2*p) : next (terms n) ≠ p := by
  rcases hs with rfl | rfl
  · have h : (terms 1).getLastD 0 = 2*2 := by rw [small_certified_prefix 1 (by decide)]; decide
    obtain rfl : n = 1 := last_injective (hx.trans h.symm)
    rw [next_is_last_next_prefix, small_certified_prefix _ (by decide)]
    decide
  · have h : (terms 6).getLastD 0 = 2*5 := by rw [small_certified_prefix 6 (by decide)]; decide
    obtain rfl : n = 6 := last_injective (hx.trans h.symm)
    rw [next_is_last_next_prefix, small_certified_prefix _ (by decide)]
    decide

/-- For every prime other than 3 and 11, a passage from its double to the prime
    continues at its triple and then at the new even record 3p-3. -/
theorem double_prime_pulse_except_three_eleven {n p : ℕ} (hp : p.Prime)
    (h3 : p ≠ 3) (h11 : p ≠ 11) (hdouble : (terms n).getLastD 0 = 2*p)
    (hprime : next (terms n) = p) : next (terms (n+1)) = 3*p ∧
    next (terms (n+2)) = 3*p-3 ∧ ∀ e ∈ terms (n+2), Even e → e < 3*p-3 := by
  have h2 : p ≠ 2 := fun heq => two_or_five_has_no_double_pulse (.inl heq) hdouble hprime
  have htriple := even_prime_entry_successor hp (hp.odd_of_ne_two h2) (by decide : Even (2 : ℕ))
    (by decide) (by have := hp.two_le; omega) hdouble hprime
  refine ⟨htriple, ?_⟩
  by_cases hlarge : 12 ≤ p
  · exact even_record_after_double_prime_pulse hp hlarge hdouble hprime htriple
  have small : ∀ q ∈ Finset.range 12, q.Prime → q ≠ 3 → q ≠ 11 → (q = 2 ∨ q = 5) ∨ q = 7 := by decide
  rcases small p (Finset.mem_range.mpr (by omega)) hp h3 h11 with hs | rfl
  · exact (two_or_five_has_no_double_pulse hs hdouble hprime).elim
  · have h : (terms 8).getLastD 0 = 2*7 := by rw [small_certified_prefix 8 (by decide)]; decide
    obtain rfl : n = 8 := last_injective (hdouble.trans h.symm)
    rw [next_is_last_next_prefix, small_certified_prefix 11 (by decide), small_certified_prefix 10 (by decide)]
    decide

/-- The actual four terms at the two excluded primes. -/
theorem double_prime_pulse_exceptions :
    ((terms 2).getLastD 0 = 6 ∧ next (terms 2) = 3 ∧ next (terms 3) = 9 ∧ next (terms 4) = 12) ∧
    ((terms 21).getLastD 0 = 22 ∧ next (terms 21) = 11 ∧ next (terms 22) = 33 ∧ next (terms 23) = 27) := by
  simp only [next_is_last_next_prefix]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals rw [small_certified_prefix _ (by decide)]; decide

/-- The precise exceptions to covering 2p by the first even term at least 3p-3. -/
theorem double_covered_at_even_threshold_iff {p : ℕ} (hp : 0 < p) :
    (∀ n z : ℕ, z ∈ terms n → Even z → 3*p-3 ≤ z → 2*p ∈ terms n) ↔
      p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 11 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      have := h 5 12 (by rw [small_certified_prefix 5 (by decide)]; decide) (by decide) (by decide)
      exact (by rw [small_certified_prefix 5 (by decide)]; decide : 2*4 ∉ terms 5) this
    constructor
    · rintro rfl
      have := h 5 12 (by rw [small_certified_prefix 5 (by decide)]; decide) (by decide) (by decide)
      exact (by rw [small_certified_prefix 5 (by decide)]; decide : 2*5 ∉ terms 5) this
    · rintro rfl
      have := h 17 30 (by rw [small_certified_prefix 17 (by decide)]; decide) (by decide) (by decide)
      exact (by rw [small_certified_prefix 17 (by decide)]; decide : 2*11 ∉ terms 17) this
  · rintro ⟨h4,h5,h11⟩ n z hm he hz
    by_cases hlarge : 12 ≤ p
    · exact double_before_even_near_triple hlarge hm he hz
    obtain ⟨m, hx⟩ := index_of_occurrence (show 1 < 2*p by omega)
      (all_positive_evens_occur _ (by omega) (show Even (2*p) from ⟨p, by omega⟩))
    rcases le_total m n with h | h
    · exact mem_history_mono h (hx ▸ last_mem_history m)
    cases m with
    | zero => exact mem_history_mono (Nat.zero_le _) (hx ▸ last_mem_history 0)
    | succ m =>
      rcases h.eq_or_lt with rfl | hlt
      · exact hx ▸ last_mem_history _
      have hn : next (terms m) = 2*p := by simpa only [terms, List.getLastD_concat] using hx
      exact (hz.not_gt (small_double_time hp (by omega) h4 h5 h11 hn z
        (mem_history_mono (by omega : n ≤ m) hm) he)).elim

/-- At a dyadic multiple of an odd target, inspect both edges of the visit.
Without the target, the only alternatives to an uninterrupted even descent
are a certified odd predecessor in value, or an odd parent exactly one of
its own prime factors above the even term. -/
theorem dyadic_visit_before_odd_target {n e k : ℕ} (hk : 1 < k) (ho : Odd k)
    (he : 0 < e) (hn : next (terms n) = 2^e*k) (hfree : k ∉ terms n) :
    let E := 2^e*k
    ((terms n).getLastD 0 = E+2 ∧ next (terms (n+1)) = E-2) ∨
      E-k.minFac ∈ terms (n+2) ∨
      ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ (terms n).getLastD 0 = E+r ∧ (E+r).minFac = r := by
  let E := 2^e*k
  have hmult : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hEk : 2*k ≤ E := Nat.mul_le_mul_right _ hmult
  have hEven : Even E := even_iff_two_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self 2 he.ne') k)
  obtain ⟨j, hj⟩ := hEven
  have hx : (terms (n+1)).getLastD 0 = E := by simpa only [terms, List.getLastD_concat] using hn
  have hoddFac {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hqE : q ∣ E) : q ∣ k := by
    rcases hq.dvd_mul.mp hqE with h | h
    · have htwo := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
      exact ((by decide : ¬Odd (2 : ℕ)) (htwo ▸ hqo)).elim
    · exact h
  by_cases hprev : E-2 ∈ terms (n+1)
  · right; left
    have hR := (pred_double_mem_iff_record (p := j) (by omega) (by omega : (terms (n+1)).getLastD 0 = 2*j)).mp
      (by simpa only [show 2*j = E by omega] using hprev)
    obtain ⟨hpar, i, hi, himax⟩ := hR
    have hbase : 2*j-2+2 = E := by omega
    have hd := Nat.minFac_prime hk.ne'
    obtain ⟨m, _, hm, hm'⟩ := odd_neighbor_after_even_record (R := 2*j-2)
      (by omega) hpar hi himax hd (ho.of_dvd_nat (Nat.minFac_dvd k))
      (hbase ▸ (Nat.minFac_dvd k).trans (dvd_mul_left k (2^e)))
      (fun q hq hqo hdq => Nat.minFac_le_of_dvd hq.one_lt (hoddFac hq hqo (hbase ▸ hdq)))
    obtain rfl : m = n+1 := last_injective ((hm.trans hbase).trans hx.symm)
    rw [hbase] at hm'
    rcases hm' with h | h
    · exact mem_history_mono (by omega : n+1 ≤ n+2) h
    · exact List.mem_append_right _ (List.mem_singleton.mpr h.symm)
  · have hnext : next (terms (n+1)) = E-2 := by
      have ht := next_even_pred (show 0 < j-1 by omega)
        (show (terms (n+1)).getLastD 0 = 2*(j-1+1) by omega)
        (fun h => hprev ((show 2*(j-1) = E-2 by omega) ▸ h))
      omega
    by_cases high : ∃ v ∈ terms n, E ≤ v ∧ Even v
    · obtain ⟨v, hv, hEv, s, hs⟩ := high
      have hf : E ∉ terms n := fun h => (next_fresh (history_wellformed n).1).2
        (hn.symm ▸ (show 2^e*k ∈ terms n from h))
      have hne : v ≠ E := fun h => hf (h ▸ hv)
      obtain ⟨c, hc, hjc, _⟩ := even_gap_current (by omega : 0 < j) (by omega : j < s)
        (show 2*s ∈ terms n by simpa only [show 2*s = v by omega] using hv)
        (fun h => hf ((show 2*j = E by omega) ▸ h))
      have hdown := descending_even_step (show Even ((terms n).getLastD 0) from ⟨c, by omega⟩)
        (hn ▸ (show Even (2^e*k) from ⟨j,hj⟩))
        (show next (terms n) < (terms n).getLastD 0 by change next (terms n) = E at hn; omega)
      exact .inl ⟨hdown.trans (congrArg (·+2) hn), hnext⟩
    · have hrec : ∀ v ∈ terms n, Even v → v < E := fun v hv hev =>
        lt_of_not_ge (fun h => high ⟨v,hv,h,hev⟩)
      rcases even_record_entry_structure hn (show Even E from ⟨j,hj⟩) hrec with ⟨_, hall⟩ | ⟨hodd, hup | hdown⟩
      · exact (hprev (mem_history_mono (Nat.le_succ n) (hall (E-2) (by omega) (by change E-2 < E; omega)
          ⟨j-1, by omega⟩))).elim
      · have hg : 1 < E.gcd ((terms n).getLastD 0) :=
          (powpred_direction hn (show 0 < E by omega)).elim
            (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
        obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg.ne'
        have hrl := hrg.trans (Nat.gcd_dvd_right _ _)
        have hrk := hoddFac hr (hodd.of_dvd_nat hrl) (hrg.trans (Nat.gcd_dvd_left _ _))
        exact (hfree (mem_before_upward_step n k (by omega)
          (hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hrk hrl)))
          (hn ▸ hup) (hn ▸ (show k < E by omega)))).elim
      · let r := ((terms n).getLastD 0).minFac
        have hsrc := (history_wellformed n).1
        have hr : r.Prime := Nat.minFac_prime (by omega)
        have hrl : r ∣ (terms n).getLastD 0 := Nat.minFac_dvd _
        change (terms n).getLastD 0 = E+r at hdown
        have hrE : r ∣ E := (show (terms n).getLastD 0-r = E by omega) ▸ Nat.dvd_sub hrl (dvd_refl r)
        exact .inr (.inr ⟨r, hr, hoddFac hr (hodd.of_dvd_nat hrl) hrE, hdown,
          congrArg Nat.minFac hdown.symm⟩)

/-- For p>3 and odd e the odd-parent alternative is impossible. Any visit
to 2^e*p which breaks the adjacent even descent therefore certifies either
p itself before the visit or the specific odd multiple (2^e-1)*p by the next step. -/
theorem odd_dyadic_visit_before_prime {n e p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (he : Odd e) (hn : next (terms n) = 2^e*p) (hfree : p ∉ terms n) :
    ((terms n).getLastD 0 = 2^e*p+2 ∧ next (terms (n+1)) = 2^e*p-2) ∨
      (2^e-1)*p ∈ terms (n+2) := by
  have hepos : 0 < e := by obtain ⟨a,ha⟩ := he; omega
  rcases dyadic_visit_before_odd_target hp.one_lt (hp.odd_of_ne_two (by omega)) hepos hn hfree
    with h | h | ⟨r, hr, hrp, _, hmin⟩
  · exact .inl h
  · right; simpa only [Nat.sub_mul, Nat.one_mul, hp.minFac_eq] using h
  · have heq : r = p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
    subst r
    have hd : 3 ∣ 2^e+1 := by simpa using (he.nat_add_dvd_pow_add_pow (x := 2) (y := 1))
    have hdp : 3 ∣ 2^e*p+p := by simpa only [Nat.add_mul, one_mul] using dvd_mul_of_dvd_left hd p
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) hdp
    omega

/-- If the earlier even coefficients were exhausted before the entry into p and mp is still
    unused just after leaving p, both neighbors are new odd multiples below mp. -/
theorem odd_coefficients_at_late_prime {i n p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hi : i < n) (hfill : ∀ c, 0 < c → c < m → Even c → c*p ∈ terms i)
    (hn : next (terms n) = p) (hmiss : m*p ∉ terms (n+2)) :
    ∃ u v : ℕ, 1 < u ∧ u < v ∧ v < m ∧ Odd u ∧ Odd v ∧
      (terms n).getLastD 0 = u*p ∧ next (terms (n+1)) = v*p ∧
      u*p ∉ terms i ∧ v*p ∉ terms i := by
  let x := (terms n).getLastD 0
  let y := next (terms (n+1))
  have hc := Finset.mem_filter.mp (below_of_next_prime hp (history_wellformed n).1 hn)
  have hpx : p < x := Finset.mem_range.mp hc.1
  have hxd : p ∣ x := prime_divides_of_gcd hp (by simpa only [Nat.gcd_comm, x] using hc.2.2.2)
  have hxy : x < y := (prime_exit_above_entry hp hn).1
  have hcur : (terms (n+1)).getLastD 0 = p := by simpa only [terms, List.getLastD_concat] using hn
  have hpy : (terms (n+1)).getLastD 0 < y := hcur ▸ hpx.trans hxy
  have hgy : 1 < y.gcd p := by
    have hypos : 0 < y := hp.pos.trans (hpx.trans hxy)
    exact hcur ▸ (powpred_direction (L := terms (n+1)) (x := y) rfl hypos).elim
      (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
  have hym : y < m*p := lt_of_not_ge fun h => hmiss
    (mem_of_upward_step (n+1) (m*p) (Nat.mul_pos (by omega) hp.pos)
      (by rw [hcur, Nat.gcd_eq_right (dvd_mul_left p m)]; exact hp.one_lt) hpy h)
  have hxnew : x ∉ terms i := by
    intro h
    obtain ⟨j, hj, hjx⟩ := (mem_history_index h).resolve_left (by have := hp.two_le; omega)
    have heq : j = n := last_injective hjx
    omega
  have hynew : y ∉ terms i := fun h =>
    (next_fresh (history_wellformed (n+1)).1).2 (mem_history_mono (by omega : i ≤ n+1) h)
  obtain ⟨u, hu'⟩ := hxd
  obtain ⟨v, hv'⟩ := prime_divides_of_gcd hp hgy
  have hu : x = u*p := hu'.trans (Nat.mul_comm _ _)
  have hv : y = v*p := hv'.trans (Nat.mul_comm _ _)
  have hu1 : 1 < u := Nat.lt_of_mul_lt_mul_right (show 1*p < u*p by rw [one_mul, ← hu]; exact hpx)
  have huv : u < v := Nat.lt_of_mul_lt_mul_right (by simpa only [← hu, ← hv] using hxy : u*p < v*p)
  have hvm : v < m := Nat.lt_of_mul_lt_mul_right (by simpa only [← hv] using hym : v*p < m*p)
  refine ⟨u, v, hu1, huv, hvm, ?_, ?_, hu, hv, hu ▸ hxnew, hv ▸ hynew⟩
  · exact Nat.not_even_iff_odd.mp fun he => (hu ▸ hxnew) (hfill u (by omega) (huv.trans hvm) he)
  · exact Nat.not_even_iff_odd.mp fun he => (hv ▸ hynew) (hfill v (by omega) hvm he)

private theorem even_cutoff_at_earlier_prime {r p i n : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hpr : p < r) (horder : i ≤ n) (hcur : (terms i).getLastD 0 = r) (hn : next (terms n) = p) :
    i < n ∧ ∀ v, 0 < v → v ≤ 2*r → Even v → v ∈ terms i := by
  have hor : Odd r := hr.odd_of_ne_two (by have := hp.two_le; omega)
  have hbefore : i < n := lt_of_le_of_ne horder fun he => by
    subst n
    have hcan := (Finset.mem_filter.mp (below_of_next_prime hp (history_wellformed i).1 hn)).2.2.2
    rw [hcur, Nat.gcd_comm] at hcan
    have hdiv := prime_divides_of_gcd hp hcan
    exact (Nat.dvd_prime hr).mp hdiv |>.elim hp.ne_one (ne_of_lt hpr)
  refine ⟨hbefore, ?_⟩
  have hd : 2*r ∈ terms i := by
    cases i with
    | zero => exact (Nat.not_even_iff_odd.mpr hor (hcur ▸ (by decide : Even (2 : ℕ)))).elim
    | succ s =>
      exact mem_history_mono (Nat.le_succ s) (double_used_before_prime hr (history_wellformed s).1
        (last_mem_history s) (by simpa only [terms, List.getLastD_concat] using hcur))
  intro v hv hvr he
  exact even_prefix_at_odd (hcur ▸ hor) hd ⟨r, by omega⟩ he hv hvr

/-- A prime visited after a prime at least twice as large has covered its quintuple
    by the very next term. -/
theorem quintuple_at_late_prime {r p i n : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hsize : 2*p ≤ r) (hi : i ≤ n) (hrpos : (terms i).getLastD 0 = r)
    (hn : next (terms n) = p) : 5*p ∈ terms (n+2) := by
  obtain ⟨hbefore, hfill⟩ := even_cutoff_at_earlier_prime hr hp (by have := hp.two_le; omega) hi hrpos hn
  by_contra hmiss
  obtain ⟨u, v, hu, huv, hv, ⟨a, ha⟩, ⟨b, hb⟩, _⟩ := odd_coefficients_at_late_prime hp (by decide : 1 < 5)
    hbefore (fun c hc hlt he => hfill _ (Nat.mul_pos hc hp.pos)
      ((Nat.mul_le_mul_right p (show c ≤ 4 by omega)).trans (by omega)) (he.mul_right p)) hn hmiss
  omega

/-- Unless the septuple has already occurred by the term after p, the later
    prime is visited in the consecutive passage 3p, p, 5p. -/
theorem septuple_or_three_five_at_late_prime {r p i n : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hsize : 3*p ≤ r) (hi : i ≤ n) (hrpos : (terms i).getLastD 0 = r)
    (hn : next (terms n) = p) : 7*p ∈ terms (n+2) ∨
    ((terms n).getLastD 0 = 3*p ∧ next (terms (n+1)) = 5*p ∧ 3*p ∉ terms i ∧ 5*p ∉ terms i) := by
  obtain ⟨hbefore, hfill⟩ := even_cutoff_at_earlier_prime hr hp (by have := hp.two_le; omega) hi hrpos hn
  by_cases h : 7*p ∈ terms (n+2)
  · exact .inl h
  obtain ⟨u, v, hu, huv, hv, ⟨a, ha⟩, ⟨b, hb⟩, hval⟩ := odd_coefficients_at_late_prime hp (by decide : 1 < 7)
    hbefore (fun c hc hlt he => hfill _ (Nat.mul_pos hc hp.pos)
      ((Nat.mul_le_mul_right p (show c ≤ 6 by omega)).trans (by omega)) (he.mul_right p)) hn h
  obtain rfl : u = 3 := by omega
  obtain rfl : v = 5 := by omega
  exact .inr hval

/-- If a later pure p-power lies below k and the prefix ends outside the
    p-multiples below k, at least two unused mixed p-multiples are needed
    below k to avoid visiting k itself. -/
theorem occurs_of_at_most_one_mixed_multiple_before_power {n i k p e : ℕ}
    (hp : p.Prime) (hd : p ∣ k) (he : 0 < e) (hni : n < i)
    (hboundary : p ∣ (terms n).getLastD 0 → k ≤ (terms n).getLastD 0)
    (hpow : (terms i).getLastD 0 = p^e) (hbelow : p^e < k)
    (hone : Set.Subsingleton {u : ℕ | u < k ∧ p ∣ u ∧
      (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ u) ∧ u ∉ terms n}) :
    ∃ t, 1 ≤ t ∧ a t = k := by
  by_contra hmiss
  let x (j : ℕ) := (terms j).getLastD 0
  change x i = p^e at hpow
  have step (j : ℕ) : x (j+1) = next (terms j) := by simp only [x, terms, List.getLastD_concat]
  have hk : 0 < k := by omega
  have enters (t : ℕ) (hnt : n < t) (hlo : x t < k) (hpt : p ∣ x t) :
      ∃ j, n < j ∧ j ≤ t ∧ x j < k ∧ p ∣ x j ∧ ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ x j := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases hdiv : p ∣ x t
      · have hlt : x t < k := by
          by_contra! hhi
          apply hmiss (occurs_of_downward_step t k hk ?_ ((step t) ▸ hlo.le) hhi)
          exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hk)
            (Nat.dvd_gcd hd hdiv))
        have ht : n < t := by
          by_contra! h
          have heq : t = n := by omega
          exact hlt.not_ge (heq ▸ hboundary (heq ▸ hdiv))
        obtain ⟨j, hnj, hjt, ht', hpd, hq⟩ := ih ht hlt hdiv
        exact ⟨j, hnj, by omega, ht', hpd, hq⟩
      · have hxpos : 2 ≤ x (t+1) := (history_wellformed _).1
        have hg : 1 < (x (t+1)).gcd (x t) :=
          (powpred_direction (step t).symm (by omega)).elim
            (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg.ne'
        have hqs := hqg.trans (Nat.gcd_dvd_right _ _)
        exact ⟨t+1, hnt, le_rfl, hlo, hpt, q, hq, fun h => hdiv (h ▸ hqs),
          hqg.trans (Nat.gcd_dvd_left _ _)⟩
  have hpi : p ∣ x i := hpow ▸ dvd_pow_self p he.ne'
  have hli : x i < k := hpow ▸ hbelow
  obtain ⟨s, hns, hsi, hslt, hps, q, hq, hqp, hqs⟩ := enters i hni hli hpi
  have hg : 1 < (x i).gcd p := by simpa only [Nat.gcd_eq_right hpi] using hp.one_lt
  obtain ⟨t, hit, htlt, _, _, _, r, z, hr, hz, hrt, hrp, hzt, _, hznd⟩ :=
    small_escape_at_missing hd hmiss hli hg
  have hpt : p ∣ x t := (((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one) ▸ hrt
  have hzp : z ≠ p := fun h => hznd (h ▸ dvd_refl p)
  have hes : s ≠ i := by
    intro heq
    have hdpi : q ∣ p^e := hpow ▸ (heq ▸ hqs)
    exact hqp (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hdpi)).resolve_left hq.ne_one)
  have fresh {j : ℕ} (hnj : n < j) : x j ∉ terms n := by
    intro hm
    obtain ⟨l, hln, h⟩ := (mem_history_index hm).resolve_left (by
      have hh : 2 ≤ x j := (history_wellformed j).1
      omega)
    have hlj : l = j := last_injective h
    omega
  have heq : x s = x t := hone ⟨hslt, hps, ⟨q, hq, hqp, hqs⟩, fresh hns⟩
    ⟨htlt, hpt, ⟨z, hz, hzp, hzt⟩, fresh (by omega)⟩
  have := last_injective heq
  omega

/-- At an odd prime p ≥ 5, its quintuple has occurred by the next term
exactly when its quadruple has occurred before p. -/
theorem quintuple_by_prime_exit_iff_quadruple_before {n p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : next (terms n) = p) : 5*p ∈ terms (n+2) ↔ 4*p ∈ terms n := by
  have ho := hp.odd_of_ne_two (by omega)
  constructor
  · intro h
    obtain ⟨j, hj, hx⟩ := (mem_history_index h).resolve_left (by omega)
    cases j with
    | zero => change 2 = 5*p at hx; omega
    | succ j =>
      have hnext : next (terms j) = 5*p := by simpa only [terms, List.getLastD_concat] using hx
      have hfour := even_multiple_before_larger_odd_multiple ho (by decide : 0 < 4)
        (by decide : Even 4) (by omega) (by decide : Odd 5) (by decide) hnext
      exact (List.mem_append.mp (mem_history_mono (by omega : j ≤ n+1) hfour)).resolve_right
        (fun h => by have := (List.mem_singleton.mp h).trans hn; omega)
  · intro h
    obtain ⟨i, hi, hx⟩ := (mem_history_index h).resolve_left (by omega)
    rcases hi.lt_or_eq with hlt | heqi
    · by_contra hmiss
      have hfour : 4*p ∈ terms i := hx ▸ last_mem_history i
      have htwo : 2*p ∈ terms i := by
        by_contra hf
        exact no_prime_multiple_before_double hp ho hf _ hfour (dvd_mul_left p 4)
      have hfill (c : ℕ) (hc : 0 < c) (hlim : c < 5) (he : Even c) : c*p ∈ terms i := by
        obtain ⟨d, hd⟩ := he
        rcases (show c = 2 ∨ c = 4 by omega) with rfl | rfl <;> assumption
      obtain ⟨u, v, hu, huv, hv, ⟨a,ha⟩, ⟨b,hb⟩, _⟩ :=
        odd_coefficients_at_late_prime hp (by decide : 1 < 5) hlt hfill hn hmiss
      omega
    · subst i
      have hcur : (terms (n+1)).getLastD 0 = p := by simpa only [terms, List.getLastD_concat] using hn
      have hgt := (prime_exit_above_entry hp hn).1
      rw [hx] at hgt
      have hg : 1 < (next (terms (n+1))).gcd p := hcur ▸
        (powpred_direction (L := terms (n+1)) rfl (show 0 < next (terms (n+1)) by omega)).elim
          (fun h => (Finset.mem_filter.mp h).2.2.2) And.right
      have hd := prime_divides_of_gcd hp hg
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub hd (dvd_mul_left p 4))
      exact mem_of_upward_step (n+1) (5*p) (by omega)
        (by rw [hcur, Nat.gcd_eq_right (dvd_mul_left p 5)]; exact hp.one_lt)
        (hcur ▸ (show p < next (terms (n+1)) by omega)) (by omega)

/-- If p first appears at index at least 5p, its quintuple occurs by the
following term. Without 4p, the prefix ending at p fits below 4p on even
entries and below 6p on odd entries. -/
theorem quintuple_at_prime_of_late_index {n p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : next (terms n) = p) (hlate : 5*p ≤ n+3) : 5*p ∈ terms (n+2) := by
  apply (quintuple_by_prime_exit_iff_quadruple_before hp h5 hn).mpr
  by_contra hfree
  have hcur : (terms (n+1)).getLastD 0 = p := by simpa only [terms, List.getLastD_concat] using hn
  have ho : Odd ((terms (n+1)).getLastD 0) := hcur ▸ hp.odd_of_ne_two (by omega)
  have hf : 4*p ∉ terms (n+1) := fun h =>
    hfree ((List.mem_append.mp h).resolve_right (fun hs => by have := (List.mem_singleton.mp hs).trans hn; omega))
  have hev (v : ℕ) (h : v ∈ terms (n+1)) (he : Even v) : v < 4*p :=
    lt_of_not_ge fun hle => hf (even_prefix_at_odd ho h he ⟨2*p, by omega⟩ (by omega) hle)
  have hodd (v : ℕ) (h : v ∈ terms (n+1)) (hv : Odd v) : v ≤ 6*p-3 := by
    by_cases hsmall : 1 < v
    · obtain ⟨w, hw, he, hsize⟩ := odd_has_large_even h hv hsmall
      have hlt := hev w hw he
      obtain ⟨t, ht⟩ := he
      omega
    · omega
  let f (v : ℕ) := if Even v then v/2 else 2*p+v/2
  have hbound {v : ℕ} (h : v ∈ terms (n+1)) : f v < 5*p-1 := by
    dsimp only [f]
    split_ifs with he
    · have := hev v h he; omega
    · have := hodd v h (Nat.not_even_iff_odd.mp he); omega
  have hcard : (terms (n+1)).toFinset.card ≤ (Finset.range (5*p-1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      exact Finset.mem_range.mpr (hbound (List.mem_toFinset.mp hv))
    · intro u hu v hv heq
      have hu' := List.mem_toFinset.mp hu
      have hv' := List.mem_toFinset.mp hv
      change f u = f v at heq
      dsimp only [f] at heq
      by_cases heu : Even u <;> by_cases hev' : Even v <;> simp only [heu, hev', if_true, if_false] at heq
      · obtain ⟨a,ha⟩ := heu; obtain ⟨b,hb⟩ := hev'; omega
      · have := hev u hu' heu; omega
      · have := hev v hv' hev'; omega
      · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp heu
        obtain ⟨b,hb⟩ := Nat.not_even_iff_odd.mp hev'
        omega
  rw [List.toFinset_card_of_nodup (history_wellformed _).2, history_length, Finset.card_range] at hcard
  omega

end OMA.S_oeis_a386482
