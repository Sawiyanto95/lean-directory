import LeanBunker.Action

open LeanSVM in
private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {b : Bool} {vo no : UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok (b, vo, no) s') :
    s.readU8 (p + off) = (if b then 1 else 0) ∧
    no = off + 1 + (if b then size else 0) ∧ s' = s := by
  unfold LeanBunker.Action.takeOpt at h
  by_cases h1 : off < len
  · simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require,
      loadU8, rawLoadU8, h1, decide_true, ite_true] at h
    unfold SolanaM.pure at h
    try dsimp only at h
    by_cases hf : s.readU8 (p + off) = 0
    · simp only [hf, beq_self_eq_true, ite_true] at h
      try dsimp only at h
      simp only [SvmStep.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
      exact ⟨hf, by simp, rfl⟩
    · have hne : (s.readU8 (p + off) == 0) = false := beq_false_of_ne hf
      simp only [hne, Bool.false_eq_true, ite_false] at h
      by_cases h2 : (s.readU8 (p + off) == 1 && decide (off + 1 + size ≤ len)) = true
      · simp only [SolanaM.bind, h2, ite_true] at h
        try dsimp only at h
        simp only [SvmStep.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
        have hflag : s.readU8 (p + off) = 1 := by
          have h3 := (Bool.and_eq_true _ _).mp h2
          simpa using h3.1
        exact ⟨hflag, by simp, rfl⟩
      · have h2' : (s.readU8 (p + off) == 1 && decide (off + 1 + size ≤ len)) = false :=
          Bool.eq_false_iff.mpr h2
        simp only [SolanaM.bind, h2', Bool.false_eq_true, ite_false] at h
        unfold SolanaM.fail at h
        try dsimp only at h
        cases h
  · simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require,
      loadU8, rawLoadU8, h1, decide_false, Bool.false_eq_true, ite_false] at h
    unfold SolanaM.fail at h
    try dsimp only at h
    cases h

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  by_cases hl : len ≥ 1
  · simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require,
      loadU8, rawLoadU8, hl, decide_true, ite_true] at h
    unfold SolanaM.pure at h
    try dsimp only at h
    by_cases ht0 : s.readU8 (p + 0) = 0
    · simp only [ht0, beq_self_eq_true, ite_true] at h
      by_cases hlen : len = 73
      · have hbeq : (len == LeanBunker.Action.WITHDRAW_LEN) = true := by
          rw [hlen]; decide
        simp only [SolanaM.bind, hbeq, ite_true, loadU64, rawLoadU64] at h
        try dsimp only at h
        simp only [SvmStep.ok.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact Or.inl ⟨rfl, hlen⟩
      · have hne : (len == LeanBunker.Action.WITHDRAW_LEN) = false :=
          beq_false_of_ne hlen
        simp only [SolanaM.bind, hne, Bool.false_eq_true, ite_false] at h
        unfold SolanaM.fail at h
        try dsimp only at h
        cases h
    · have hne0 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = false :=
        beq_false_of_ne ht0
      simp only [hne0, Bool.false_eq_true, ite_false] at h
      by_cases ht1 : s.readU8 (p + 0) = 1
      · simp only [ht1, beq_self_eq_true, ite_true] at h
        by_cases hlen : len = 65
        · have hbeq : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = true := by
            rw [hlen]; decide
          simp only [SolanaM.bind, hbeq, ite_true] at h
          try dsimp only at h
          simp only [SvmStep.ok.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Or.inr (Or.inl ⟨rfl, hlen⟩)
        · have hne : (len == LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN) = false :=
            beq_false_of_ne hlen
          simp only [SolanaM.bind, hne, Bool.false_eq_true, ite_false] at h
          unfold SolanaM.fail at h
          try dsimp only at h
          cases h
      · have hne1 :
            (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = false :=
          beq_false_of_ne ht1
        simp only [hne1, Bool.false_eq_true, ite_false] at h
        by_cases ht2 : s.readU8 (p + 0) = 2
        · simp only [ht2, beq_self_eq_true, ite_true] at h
          simp only [SolanaM.bind] at h
          cases h1 : LeanBunker.Action.takeOpt p len 33 8 s with
          | err c s1 =>
            rw [h1] at h
            try dsimp only at h
            cases h
          | ok x s1 =>
            obtain ⟨b1, vo1, o1⟩ := x
            obtain ⟨hf1, ho1, hs1⟩ := takeOpt_ok h1
            rw [h1, hs1] at h
            try dsimp only at h
            try simp only [Bind.bind, SolanaM.bind] at h
            cases h2 : LeanBunker.Action.takeOpt p len o1 8 s with
            | err c s2 =>
              rw [h2] at h
              try dsimp only at h
              cases h
            | ok x s2 =>
              obtain ⟨b2, vo2, o2⟩ := x
              obtain ⟨hf2, ho2, hs2⟩ := takeOpt_ok h2
              rw [h2, hs2] at h
              try dsimp only at h
              try simp only [Bind.bind, SolanaM.bind] at h
              cases h3 : LeanBunker.Action.takeOpt p len o2 32 s with
              | err c s3 =>
                rw [h3] at h
                try dsimp only at h
                cases h
              | ok x s3 =>
                obtain ⟨b3, vo3, o3⟩ := x
                obtain ⟨hf3, ho3, hs3⟩ := takeOpt_ok h3
                rw [h3, hs3] at h
                try dsimp only at h
                by_cases hlen : o3 = len
                · have hbeq : (o3 == len) = true := by simp [hlen]
                  simp only [hbeq, ite_true] at h
                  try dsimp only at h
                  cases b1 <;> cases b2 <;> cases b3 <;>
                    simp only [Bool.false_eq_true, ite_false, ite_true, SolanaM.bind,
                      loadU64, rawLoadU64] at h
                  all_goals try dsimp only at h
                  all_goals simp only [SvmStep.ok.injEq] at h
                  all_goals obtain ⟨rfl, -⟩ := h
                  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at hf1 hf2 hf3 ho1 ho2 ho3 ⊢
                  all_goals subst ho1
                  all_goals subst ho2
                  all_goals subst ho3
                  all_goals refine Or.inr (Or.inr (Or.inl ⟨trivial, hf1, ?_, ?_, ?_⟩))
                  all_goals (first
                    | (refine Eq.trans ?_ hf2
                       congr 1
                       rw [UInt64.add_assoc, UInt64.add_assoc]
                       congr 1 <;> decide)
                    | (refine Eq.trans ?_ hf3
                       congr 1
                       rw [UInt64.add_assoc, UInt64.add_assoc]
                       congr 1 <;> decide)
                    | (rw [← hlen]; decide))
                · have hne : (o3 == len) = false := beq_false_of_ne hlen
                  simp only [hne, Bool.false_eq_true, ite_false] at h
                  unfold SolanaM.fail at h
                  try dsimp only at h
                  cases h
        · have hne2 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = false :=
            beq_false_of_ne ht2
          simp only [hne2, Bool.false_eq_true, ite_false] at h
          by_cases ht3 : s.readU8 (p + 0) = 3
          · simp only [ht3, beq_self_eq_true, ite_true] at h
            by_cases hlen : len = 899
            · have hbeq : (len == LeanBunker.Action.REPLACE_KEY_LEN) = true := by
                rw [hlen]; decide
              simp only [SolanaM.bind, hbeq, ite_true, rawLoadU8] at h
              try dsimp only at h
              simp only [SvmStep.ok.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlen⟩)))
            · have hne : (len == LeanBunker.Action.REPLACE_KEY_LEN) = false :=
                beq_false_of_ne hlen
              simp only [SolanaM.bind, hne, Bool.false_eq_true, ite_false] at h
              unfold SolanaM.fail at h
              try dsimp only at h
              cases h
          · have hne3 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = false :=
              beq_false_of_ne ht3
            simp only [hne3, Bool.false_eq_true, ite_false] at h
            by_cases ht4 : s.readU8 (p + 0) = 4
            · simp only [ht4, beq_self_eq_true, ite_true] at h
              by_cases hlen : len = 2
              · have hbeq : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = true := by
                  rw [hlen]; decide
                simp only [SolanaM.bind, hbeq, ite_true, rawLoadU8] at h
                try dsimp only at h
                simp only [SvmStep.ok.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hlen⟩)))
              · have hne : (len == LeanBunker.Action.SET_THRESHOLD_LEN) = false :=
                  beq_false_of_ne hlen
                simp only [SolanaM.bind, hne, Bool.false_eq_true, ite_false] at h
                unfold SolanaM.fail at h
                try dsimp only at h
                cases h
            · have hne4 :
                  (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = false :=
                beq_false_of_ne ht4
              simp only [hne4, Bool.false_eq_true, ite_false] at h
              unfold SolanaM.fail at h
              try dsimp only at h
              cases h
  · simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require,
      loadU8, rawLoadU8, hl, decide_false, Bool.false_eq_true, ite_false] at h
    unfold SolanaM.fail at h
    try dsimp only at h
    cases h
