import AmmMath.TickMath

open AmmMath.TickMath

private theorem aux_mulShift_mul_le (r c : Nat) : mulShift r c * Q64 ≤ r * c :=
  Nat.div_mul_le_self _ _

private theorem aux_lt_mulShift_succ_mul (r c : Nat) :
    r * c < (mulShift r c + 1) * Q64 := by
  unfold mulShift Q64
  have h1 := Nat.div_add_mod (r * c) (2 ^ 64)
  have h2 : r * c % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  omega

private theorem aux_mulShift_le_self (r c : Nat) (hc : c ≤ Q64) :
    mulShift r c ≤ r := by
  unfold mulShift
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm Q64 r]
  exact Nat.mul_le_mul_left r hc

private theorem aux_factors_bounds : ∀ p ∈ FACTORS, 0 < p.2 ∧ p.2 ≤ Q64 := by
  decide

private theorem aux_applyBits_le (l : List (Nat × Nat)) (a r : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits]
    refine Nat.le_trans (ih _ hrest) ?_
    split
    · exact aux_mulShift_le_self r c hc
    · exact Nat.le_refl _

private theorem aux_applyBits_ge (l : List (Nat × Nat)) (a r r' : Nat)
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (h : r' ≤ r) :
    applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    refine ih _ _ hrest ?_
    split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)
    · exact Nat.le_trans (aux_mulShift_le_self r' c hc) h

private theorem aux_ratio_ge (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  have hinit : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · decide
  have h := aux_applyBits_ge FACTORS a _ _
    (fun p hp => (aux_factors_bounds p hp).2) hinit
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  unfold ratioAtAbsTick
  omega

private theorem aux_ratio_pos (a : Nat) : 0 < ratioAtAbsTick a :=
  Nat.lt_of_lt_of_le (by decide) (aux_ratio_ge a)

/-- Key estimate: running the same factor steps from two starting values
keeps them proportional, up to one unit of floor error per step. -/
private theorem aux_applyBits_mul_le (l : List (Nat × Nat)) (a x y : Nat)
    (hl : ∀ p ∈ l, 0 < p.2 ∧ p.2 ≤ Q64) :
    applyBits a l y * x ≤ y * (applyBits a l x + l.length) := by
  induction l generalizing x y with
  | nil =>
    simp only [applyBits, List.length_nil, Nat.add_zero]
    exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : 0 < c ∧ c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, 0 < q.2 ∧ q.2 ≤ Q64 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, List.length_cons]
    split
    · have ih' := ih (mulShift x c) (mulShift y c) hrest
      have hFy_le : applyBits a rest (mulShift y c) ≤ mulShift y c :=
        aux_applyBits_le rest a _ (fun q hq => (hrest q hq).2)
      have hy1 : mulShift y c * Q64 ≤ y * c := aux_mulShift_mul_le y c
      have hx1 : x * c < (mulShift x c + 1) * Q64 :=
        aux_lt_mulShift_succ_mul x c
      have hFyQ : applyBits a rest (mulShift y c) * Q64 ≤ y * c :=
        Nat.le_trans (Nat.mul_le_mul_right Q64 hFy_le) hy1
      apply Nat.le_of_mul_le_mul_right (c := c) _ hc.1
      calc (applyBits a rest (mulShift y c) * x) * c
          = applyBits a rest (mulShift y c) * (x * c) := by ac_rfl
        _ ≤ applyBits a rest (mulShift y c) * ((mulShift x c + 1) * Q64) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt hx1)
        _ = applyBits a rest (mulShift y c) * mulShift x c * Q64
              + applyBits a rest (mulShift y c) * Q64 := by grind
        _ ≤ mulShift y c * (applyBits a rest (mulShift x c) + rest.length) * Q64
              + y * c :=
            Nat.add_le_add (Nat.mul_le_mul_right Q64 ih') hFyQ
        _ ≤ y * c * (applyBits a rest (mulShift x c) + rest.length) + y * c := by
            apply Nat.add_le_add_right _ _
            have heq : mulShift y c * (applyBits a rest (mulShift x c) + rest.length) * Q64
                = (mulShift y c * Q64) * (applyBits a rest (mulShift x c) + rest.length) := by
              ac_rfl
            rw [heq]
            exact Nat.mul_le_mul_right _ hy1
        _ = (y * (applyBits a rest (mulShift x c) + (rest.length + 1))) * c := by
            grind
    · have ih' := ih x y hrest
      refine Nat.le_trans ih' ?_
      exact Nat.mul_le_mul_left y (by omega)

private theorem aux_applyBits_append :
    ∀ (l1 l2 : List (Nat × Nat)) (a r : Nat),
      applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  intro l1
  induction l1 with
  | nil => intro l2 a r; rfl
  | cons p rest ih =>
    intro l2 a r
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih l2 a _

private theorem aux_applyBits_congr (l : List (Nat × Nat)) (a b r : Nat)
    (h : ∀ p ∈ l, b.testBit p.1 = a.testBit p.1) :
    applyBits b l r = applyBits a l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hhead : b.testBit i = a.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, b.testBit q.1 = a.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hhead]
    exact ih _ hrest

private theorem aux_ratio_eq (a : Nat) :
    ratioAtAbsTick a = applyBits a ((0, BIT0_FACTOR) :: FACTORS) Q64 := by
  have hmul : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := by
    unfold mulShift Q64; decide
  by_cases hb : a.testBit 0 = true <;> simp [ratioAtAbsTick, applyBits, hb, hmul]

/-- One successor step, given a split of the factor list at the trailing-ones
boundary: the low part evaluates to `x` for `a` and to `y` for `a + 1`, with
`y * Q64 ≤ x * BIT0_FACTOR`, and the high part sees the same bits. -/
private theorem aux_succ_lt_of_split {a : Nat} {low high : List (Nat × Nat)}
    {x y : Nat}
    (hL : (0, BIT0_FACTOR) :: FACTORS = low ++ high)
    (hx : applyBits a low Q64 = x)
    (hy : applyBits (a + 1) low Q64 = y)
    (hbits : ∀ p ∈ high, (a + 1).testBit p.1 = a.testBit p.1)
    (hxy : y * Q64 ≤ x * BIT0_FACTOR)
    (hxpos : 0 < x)
    (hhigh : ∀ p ∈ high, 0 < p.2 ∧ p.2 ≤ Q64)
    (hlen : high.length ≤ 18) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hra : ratioAtAbsTick a = applyBits a high x := by
    rw [aux_ratio_eq, hL, aux_applyBits_append, hx]
  have hrb : ratioAtAbsTick (a + 1) = applyBits a high y := by
    rw [aux_ratio_eq, hL, aux_applyBits_append, hy]
    exact aux_applyBits_congr high a (a + 1) y hbits
  have hge : 76162531 ≤ applyBits a high x := by
    have h := aux_ratio_ge a
    rwa [hra] at h
  have key := aux_applyBits_mul_le high a x y hhigh
  have step : applyBits a high y * Q64
      ≤ BIT0_FACTOR * (applyBits a high x + high.length) := by
    apply Nat.le_of_mul_le_mul_right (c := x) _ hxpos
    calc (applyBits a high y * Q64) * x
        = (applyBits a high y * x) * Q64 := by ac_rfl
      _ ≤ (y * (applyBits a high x + high.length)) * Q64 :=
          Nat.mul_le_mul_right Q64 key
      _ = (y * Q64) * (applyBits a high x + high.length) := by ac_rfl
      _ ≤ (x * BIT0_FACTOR) * (applyBits a high x + high.length) :=
          Nat.mul_le_mul_right _ hxy
      _ = (BIT0_FACTOR * (applyBits a high x + high.length)) * x := by ac_rfl
  rw [hrb, hra]
  unfold Q64 BIT0_FACTOR at step
  omega

private theorem aux_exists_trailing :
    ∀ n a, a + 1 < 2 ^ n → ∃ k, k < n ∧ a % 2 ^ (k + 1) = 2 ^ k - 1 := by
  intro n
  induction n with
  | zero => intro a ha; omega
  | succ n ih =>
    intro a ha
    by_cases heven : a % 2 = 0
    · exact ⟨0, by omega, by simpa using heven⟩
    · have hodd : a % 2 = 1 := by omega
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ac_rfl
      obtain ⟨k, hk, hkmod⟩ := ih (a / 2) (by omega)
      refine ⟨k + 1, by omega, ?_⟩
      have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
      have hpow2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos _
      have hpos1 : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      have hdivmod := Nat.div_add_mod (a / 2) (2 ^ (k + 1))
      rw [hkmod] at hdivmod
      have heq : a = (2 ^ (k + 1) - 1)
          + 2 ^ (k + 1 + 1) * ((a / 2) / 2 ^ (k + 1)) := by
        have hprod : 2 ^ (k + 1 + 1) * ((a / 2) / 2 ^ (k + 1))
            = 2 * (2 ^ (k + 1) * ((a / 2) / 2 ^ (k + 1))) := by
          rw [hpow2]; ac_rfl
        omega
      rw [heq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)

private theorem aux_ratio_succ_lt (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk19, hkmod⟩ := aux_exists_trailing 19 a (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR)])
      (high := [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
        (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
        (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
        (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
        (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
        (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18446744073709551616) (y := BIT0_FACTOR) rfl
      (by
        have hb0 : a.testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 1 = a.testBit 1
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 1 = a / 2 ^ 1 := by omega
          rw [hdiv]
        · show (a + 1).testBit 2 = a.testBit 2
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 2 = a / 2 ^ 2 := by omega
          rw [hdiv]
        · show (a + 1).testBit 3 = a.testBit 3
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 3 = a / 2 ^ 3 := by omega
          rw [hdiv]
        · show (a + 1).testBit 4 = a.testBit 4
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 4 = a / 2 ^ 4 := by omega
          rw [hdiv]
        · show (a + 1).testBit 5 = a.testBit 5
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 5 = a / 2 ^ 5 := by omega
          rw [hdiv]
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk1 : k = 1
  · subst hk1
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000)])
      (high := [(2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000),
        (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800),
        (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000),
        (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000),
        (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
        (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18445821805675395072) (y := 0xfff97272373d4000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 2 = a.testBit 2
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 2 = a / 2 ^ 2 := by omega
          rw [hdiv]
        · show (a + 1).testBit 3 = a.testBit 3
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 3 = a / 2 ^ 3 := by omega
          rw [hdiv]
        · show (a + 1).testBit 4 = a.testBit 4
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 4 = a / 2 ^ 4 := by omega
          rw [hdiv]
        · show (a + 1).testBit 5 = a.testBit 5
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 5 = a / 2 ^ 5 := by omega
          rw [hdiv]
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk2 : k = 2
  · subst hk2
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000)])
      (high := [(3, 0xffe5caca7e10f000), (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800),
        (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000),
        (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000),
        (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00),
        (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c),
        (18, 0x2216e584f5fa)]) (x := 18443977407934601305) (y := 0xfff2e50f5f657000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 3 = a.testBit 3
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 3 = a / 2 ^ 3 := by omega
          rw [hdiv]
        · show (a + 1).testBit 4 = a.testBit 4
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 4 = a / 2 ^ 4 := by omega
          rw [hdiv]
        · show (a + 1).testBit 5 = a.testBit 5
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 5 = a / 2 ^ 5 := by omega
          rw [hdiv]
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk3 : k = 3
  · subst hk3
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000)])
      (high := [(4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
        (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
        (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
        (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
        (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18440289165698571674) (y := 0xffe5caca7e10f000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 4 = a.testBit 4
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 4 = a / 2 ^ 4 := by omega
          rw [hdiv]
        · show (a + 1).testBit 5 = a.testBit 5
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 5 = a / 2 ^ 5 := by omega
          rw [hdiv]
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk4 : k = 4
  · subst hk4
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000)])
      (high := [(5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800),
        (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000),
        (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000),
        (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
        (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18432914893692470403) (y := 0xffcb9843d60f7000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 5 = a.testBit 5
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 5 = a / 2 ^ 5 := by omega
          rw [hdiv]
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk5 : k = 5
  · subst hk5
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800)])
      (high := [(6, 0xff2ea16466c9b000), (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000),
        (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000),
        (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00),
        (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c),
        (18, 0x2216e584f5fa)]) (x := 18418175195415540256) (y := 0xff973b41fa98e800) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 6 = a.testBit 6
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 6 = a / 2 ^ 6 := by omega
          rw [hdiv]
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk6 : k = 6
  · subst hk6
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000)])
      (high := [(7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
        (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
        (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
        (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18388731148799056322) (y := 0xff2ea16466c9b000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 7 = a.testBit 7
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 7 = a / 2 ^ 7 := by omega
          rw [hdiv]
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk7 : k = 7
  · subst hk7
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800)])
      (high := [(8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000),
        (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000),
        (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
        (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 18329984191681429728) (y := 0xfe5dee046a9a3800) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 8 = a.testBit 8
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 8 = a / 2 ^ 8 := by omega
          rw [hdiv]
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk8 : k = 8
  · subst hk8
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000)])
      (high := [(9, 0xf987a7253ac65800), (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000),
        (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00),
        (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c),
        (18, 0x2216e584f5fa)]) (x := 18213052719148865012) (y := 0xfcbe86c7900bb000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 9 = a.testBit 9
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 9 = a / 2 ^ 9 := by omega
          rw [hdiv]
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk9 : k = 9
  · subst hk9
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800)])
      (high := [(10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
        (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
        (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 17981422819357952666) (y := 0xf987a7253ac65800) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 10 = a.testBit 10
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 10 = a / 2 ^ 10 := by omega
          rw [hdiv]
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk10 : k = 10
  · subst hk10
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000)])
      (high := [(11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000),
        (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
        (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 17526963021261866635) (y := 0xf3392b0822bb6000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 11 = a.testBit 11
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 11 = a / 2 ^ 11 := by omega
          rw [hdiv]
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk11 : k = 11
  · subst hk11
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000)])
      (high := [(12, 0xd097f3bdfd2f2000), (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00),
        (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c),
        (18, 0x2216e584f5fa)]) (x := 16652210978343902665) (y := 0xe7159475a2caf000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 12 = a.testBit 12
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 12 = a / 2 ^ 12 := by omega
          rw [hdiv]
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk12 : k = 12
  · subst hk12
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000)])
      (high := [(13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
        (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 15031501797420854576) (y := 0xd097f3bdfd2f2000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 13 = a.testBit 13
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 13 = a / 2 ^ 13 := by omega
          rw [hdiv]
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk13 : k = 13
  · subst hk13
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000)])
      (high := [(14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500),
        (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 12247947330324981103) (y := 0xa9f746462d9f8000) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show (a + 1).testBit 14 = a.testBit 14
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 14 = a / 2 ^ 14 := by omega
          rw [hdiv]
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk14 : k = 14
  · subst hk14
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00)])
      (high := [(15, 0x31be135f97ed3200), (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 8131771826986601598) (y := 0x70d869a156f31c00) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb14 : a.testBit 14 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc14 : (a + 1).testBit 14 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show (a + 1).testBit 15 = a.testBit 15
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 15 = a / 2 ^ 15 := by omega
          rw [hdiv]
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk15 : k = 15
  · subst hk15
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200)])
      (high := [(16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 3584502866427774895) (y := 0x31be135f97ed3200) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb14 : a.testBit 14 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb15 : a.testBit 15 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc14 : (a + 1).testBit 14 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc15 : (a + 1).testBit 15 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · show (a + 1).testBit 16 = a.testBit 16
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 16 = a / 2 ^ 16 := by omega
          rw [hdiv]
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk16 : k = 16
  · subst hk16
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
      (16, 0x9aa508b5b85a500)])
      (high := [(17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]) (x := 696492473860388424) (y := 0x9aa508b5b85a500) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb14 : a.testBit 14 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb15 : a.testBit 15 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb16 : a.testBit 16 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc14 : (a + 1).testBit 14 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc15 : (a + 1).testBit 15 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc16 : (a + 1).testBit 16 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · show (a + 1).testBit 17 = a.testBit 17
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 17 = a / 2 ^ 17 := by omega
          rw [hdiv]
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk17 : k = 17
  · subst hk17
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
      (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c)])
      (high := [(18, 0x2216e584f5fa)]) (x := 26296104664138151) (y := 0x5d6af8dedc582c) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb14 : a.testBit 14 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb15 : a.testBit 15 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb16 : a.testBit 16 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb17 : a.testBit 17 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc14 : (a + 1).testBit 14 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc15 : (a + 1).testBit 15 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc16 : (a + 1).testBit 16 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc17 : (a + 1).testBit 17 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17]
        decide)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · show (a + 1).testBit 18 = a.testBit 18
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (a + 1) / 2 ^ 18 = a / 2 ^ 18 := by omega
          rw [hdiv])
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  by_cases hk18 : k = 18
  · subst hk18
    exact aux_succ_lt_of_split (low := [(0, BIT0_FACTOR), (1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
      (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
      (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
      (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
      (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
      (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)])
      (high := []) (x := 37483609361155) (y := 0x2216e584f5fa) rfl
      (by
        have hb0 : a.testBit 0 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb1 : a.testBit 1 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb2 : a.testBit 2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb3 : a.testBit 3 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb4 : a.testBit 4 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb5 : a.testBit 5 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb6 : a.testBit 6 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb7 : a.testBit 7 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb8 : a.testBit 8 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb9 : a.testBit 9 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb10 : a.testBit 10 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb11 : a.testBit 11 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb12 : a.testBit 12 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb13 : a.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb14 : a.testBit 14 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb15 : a.testBit 15 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb16 : a.testBit 16 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb17 : a.testBit 17 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hb18 : a.testBit 18 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18]
        decide)
      (by
        have hc0 : (a + 1).testBit 0 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc1 : (a + 1).testBit 1 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc2 : (a + 1).testBit 2 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc3 : (a + 1).testBit 3 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc4 : (a + 1).testBit 4 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc5 : (a + 1).testBit 5 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc6 : (a + 1).testBit 6 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc7 : (a + 1).testBit 7 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc8 : (a + 1).testBit 8 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc9 : (a + 1).testBit 9 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc10 : (a + 1).testBit 10 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc11 : (a + 1).testBit 11 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc12 : (a + 1).testBit 12 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc13 : (a + 1).testBit 13 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc14 : (a + 1).testBit 14 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc15 : (a + 1).testBit 15 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc16 : (a + 1).testBit 16 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc17 : (a + 1).testBit 17 = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        have hc18 : (a + 1).testBit 18 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        simp only [applyBits, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18]
        decide)
      (by intro p hp; simp at hp)
      (by unfold Q64 BIT0_FACTOR; decide) (by decide) (by decide) (by decide)
  exfalso; omega

private theorem aux_ratio_add_succ_lt :
    ∀ d a, a + (d + 1) ≤ 443636 → ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick a := by
  intro d
  induction d with
  | zero =>
    intro a hb
    exact aux_ratio_succ_lt a (by omega)
  | succ d ih =>
    intro a hb
    have h1 := ih (a + 1) (by omega)
    have h2 := aux_ratio_succ_lt a (by omega)
    have heq : a + (d + 1 + 1) = (a + 1) + (d + 1) := by omega
    rw [heq]
    exact Nat.lt_trans h1 h2

private theorem aux_ratio_strictAnti {a b : Nat} (hab : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  rw [hd]
  exact aux_ratio_add_succ_lt d a (by omega)

private theorem aux_ratio_le_bit0 (a : Nat) (h1 : 1 ≤ a) (ha : a ≤ 443636) :
    ratioAtAbsTick a ≤ BIT0_FACTOR := by
  by_cases h : a = 1
  · subst h; exact Nat.le_refl _
  · have hlt := aux_ratio_strictAnti (a := 1) (b := a) (by omega) ha
    exact Nat.le_of_lt hlt

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht' : t' ≤ 0
  · have habs : t'.natAbs < t.natAbs := by omega
    have hb : t.natAbs ≤ 443636 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact aux_ratio_strictAnti habs hb
  by_cases ht : 0 ≤ t
  · have hbabs : t.natAbs < t'.natAbs := by omega
    have hb : t'.natAbs ≤ 443636 := by omega
    have hratio_pos : 0 < ratioAtAbsTick t'.natAbs := aux_ratio_pos _
    have hle_bit0 : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR :=
      aux_ratio_le_bit0 _ (by omega) hb
    unfold sqrtPriceAtTick
    rw [ite_eq_left (by omega : 0 < t')]
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_right (by omega : ¬ 0 < (0 : Int))]
      show Q64 < U128_MAX / ratioAtAbsTick t'.natAbs
      apply Nat.lt_of_succ_le
      rw [Nat.le_div_iff_mul_le hratio_pos]
      calc (Q64 + 1) * ratioAtAbsTick t'.natAbs
          ≤ (Q64 + 1) * BIT0_FACTOR := Nat.mul_le_mul_left _ hle_bit0
        _ ≤ U128_MAX := by unfold Q64 BIT0_FACTOR U128_MAX; decide
    · rw [ite_eq_left (by omega : 0 < t)]
      have hle_bit0_a : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR :=
        aux_ratio_le_bit0 _ (by omega) (by omega)
      have hratio : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        aux_ratio_strictAnti hbabs hb
      have hD : ratioAtAbsTick t'.natAbs
          ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
        rw [Nat.le_div_iff_mul_le (aux_ratio_pos _)]
        calc ratioAtAbsTick t'.natAbs * ratioAtAbsTick t.natAbs
            ≤ BIT0_FACTOR * BIT0_FACTOR := Nat.mul_le_mul hle_bit0 hle_bit0_a
          _ ≤ U128_MAX := by unfold BIT0_FACTOR U128_MAX; decide
      apply Nat.lt_of_succ_le
      rw [Nat.le_div_iff_mul_le hratio_pos]
      calc (U128_MAX / ratioAtAbsTick t.natAbs + 1) * ratioAtAbsTick t'.natAbs
          = (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
              + ratioAtAbsTick t'.natAbs := by grind
        _ ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t'.natAbs
              + (U128_MAX / ratioAtAbsTick t.natAbs) :=
            Nat.add_le_add_left hD _
        _ = (U128_MAX / ratioAtAbsTick t.natAbs)
              * (ratioAtAbsTick t'.natAbs + 1) := by grind
        _ ≤ (U128_MAX / ratioAtAbsTick t.natAbs) * ratioAtAbsTick t.natAbs :=
            Nat.mul_le_mul_left _ hratio
        _ ≤ U128_MAX := Nat.div_mul_le_self _ _
  · have hle_bit0_t : ratioAtAbsTick t.natAbs ≤ BIT0_FACTOR :=
      aux_ratio_le_bit0 _ (by omega) (by omega)
    have hle_bit0_t' : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR :=
      aux_ratio_le_bit0 _ (by omega) (by omega)
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_left (by omega : 0 < t')]
    refine Nat.lt_of_le_of_lt hle_bit0_t ?_
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le (aux_ratio_pos _)]
    calc (BIT0_FACTOR + 1) * ratioAtAbsTick t'.natAbs
        ≤ (BIT0_FACTOR + 1) * BIT0_FACTOR := Nat.mul_le_mul_left _ hle_bit0_t'
      _ ≤ U128_MAX := by unfold BIT0_FACTOR U128_MAX; decide
