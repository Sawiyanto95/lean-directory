import LeanGuard

open LeanGuard

private theorem aux_takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · rename_i hw
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨by simp [List.length_take, hw], (List.take_append_drop w bs).symm⟩
  · cases h

private theorem aux_decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem aux_encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w → encLE w (decLE k) = k
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | w + 1, b :: bs, h => by
    have hlen : bs.length = w := by simpa using h
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [encLE, decLE]
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    rw [hdiv, hmod, aux_encLE_decLE w bs hlen]
    congr 1
    exact UInt8.ofNat_toNat

private theorem aux_readLE_spec {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some] at h
    injection h with h1
    injection h1 with h2 h3
    obtain ⟨hklen, hbs⟩ := aux_takeN_spec ht
    subst h3
    rw [hbs, ← h2, aux_encLE_decLE w k hklen]

private theorem aux_bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ a, o = some a ∧ f a = some y := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem aux_except_bind_ok {α β : Type} {x : Except Reason α} {f : α → Except Reason β}
    {y : β} (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem aux_need_spec {α : Type} {o : Option α} {a : α} (h : need o = .ok a) :
    o = some a := by
  unfold need at h
  cases o with
  | none => cases h
  | some a' =>
    injection h with h
    rw [h]

private theorem aux_uint8_toNat_ne_zero {b : UInt8} (h : b ≠ 0) : b.toNat ≠ 0 := by
  intro hh
  apply h
  have : b = UInt8.ofNat b.toNat := UInt8.ofNat_toNat.symm
  rw [hh] at this
  exact this

private theorem aux_decCompact_spec {bs : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    simp only [decCompact] at h
    split at h
    · rename_i hb
      injection h with h1
      injection h1 with h2 h3
      subst h2; subst h3
      have hb128 : b0.toNat < 128 := by
        simp only [UInt8.lt_iff_toNat_lt] at hb
        change b0.toNat < 128 at hb
        exact hb
      simp [encCompact, hb128]
    · rename_i hb
      have hb128 : 128 ≤ b0.toNat := by
        simp only [UInt8.lt_iff_toNat_lt] at hb
        change ¬ b0.toNat < 128 at hb
        omega
      have hb256 : b0.toNat < 256 := b0.toNat_lt
      cases r0 with
      | nil => simp at h
      | cons b1 r1 =>
        dsimp only at h
        split at h
        · rename_i hb1
          split at h
          · cases h
          · rename_i hb1ne
            injection h with h1
            injection h1 with h2 h3
            subst h2; subst h3
            have hb1lt : b1.toNat < 128 := by
              simp only [UInt8.lt_iff_toNat_lt] at hb1
              change b1.toNat < 128 at hb1
              exact hb1
            have hb1pos : 1 ≤ b1.toNat :=
              Nat.pos_of_ne_zero (aux_uint8_toNat_ne_zero hb1ne)
            have hmul : 128 * b1.toNat ≤ 128 * 127 :=
              Nat.mul_le_mul_left 128 (by omega)
            have henc : encCompact (b0.toNat - 128 + 128 * b1.toNat) = [b0, b1] := by
              have h1 : ¬ (b0.toNat - 128 + 128 * b1.toNat < 0x80) := by omega
              have h2 : b0.toNat - 128 + 128 * b1.toNat < 0x4000 := by omega
              have hmod : (b0.toNat - 128 + 128 * b1.toNat) % 128 = b0.toNat - 128 := by omega
              have hdiv : (b0.toNat - 128 + 128 * b1.toNat) / 128 = b1.toNat := by omega
              have hhead : b0.toNat - 128 + 128 = b0.toNat := by omega
              simp [encCompact, h1, h2, hmod, hdiv, hhead]
            rw [henc]
            rfl
        · rename_i hb1
          have hb1ge : 128 ≤ b1.toNat := by
            simp only [UInt8.lt_iff_toNat_lt] at hb1
            change ¬ b1.toNat < 128 at hb1
            omega
          have hb1lt : b1.toNat < 256 := b1.toNat_lt
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            dsimp only at h
            split at h
            · cases h
            · rename_i hb2
              obtain ⟨hb2ne, hb2le⟩ := not_or.mp hb2
              have hb2pos : 1 ≤ b2.toNat :=
                Nat.pos_of_ne_zero (aux_uint8_toNat_ne_zero hb2ne)
              have hb2le3 : b2.toNat ≤ 3 := by
                have hnot : ¬ 3 < b2.toNat := fun hgt => hb2le (by
                  simp only [gt_iff_lt, UInt8.lt_iff_toNat_lt]
                  change 3 < b2.toNat
                  exact hgt)
                omega
              injection h with h1
              injection h1 with h2 h3
              subst h2; subst h3
              have hmul : 128 * (b1.toNat - 128) ≤ 128 * 127 :=
                Nat.mul_le_mul_left 128 (by omega)
              have hmul2 : 16384 * b2.toNat ≤ 16384 * 3 :=
                Nat.mul_le_mul_left 16384 hb2le3
              have henc : encCompact
                  (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat)
                  = [b0, b1, b2] := by
                have h1 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128)
                    + 16384 * b2.toNat < 0x80) := by omega
                have h2 : ¬ (b0.toNat - 128 + 128 * (b1.toNat - 128)
                    + 16384 * b2.toNat < 0x4000) := by omega
                have hmod : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                    + 16384 * b2.toNat) % 128 = b0.toNat - 128 := by omega
                have hdivmod : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                    + 16384 * b2.toNat) / 128 % 128 = b1.toNat - 128 := by omega
                have hdiv : (b0.toNat - 128 + 128 * (b1.toNat - 128)
                    + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
                have hhead : b0.toNat - 128 + 128 = b0.toNat := by omega
                have hmid : b1.toNat - 128 + 128 = b1.toNat := by omega
                simp [encCompact, h1, h2, hmod, hdivmod, hdiv, hhead, hmid]
              rw [henc]
              rfl

private theorem aux_readKeys_spec :
    ∀ {nk : Nat} {bs : Bytes} {keys : List Pubkey} {r : Bytes},
      readKeys nk bs = some (keys, r) → keys.length = nk ∧ bs = keys.flatten ++ r
  | 0, bs, keys, r, h => by
    simp only [readKeys] at h
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨rfl, by simp⟩
  | nk + 1, bs, keys, r, h => by
    simp only [readKeys] at h
    obtain ⟨⟨k, r1⟩, h1, h⟩ := aux_bind_some h
    dsimp only at h
    obtain ⟨⟨ks, r2⟩, h2, h⟩ := aux_bind_some h
    dsimp only at h
    injection h with h1'
    injection h1' with hkeys hr
    subst hkeys; subst hr
    obtain ⟨_, hbs⟩ := aux_takeN_spec h1
    obtain ⟨hkslen, hr1⟩ := aux_readKeys_spec h2
    constructor
    · simp [hkslen]
    · simp [hbs, hr1, List.append_assoc]

private def aux_encodeIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private theorem aux_readIx_spec {bs : Bytes} {ix : CIx} {r : Bytes}
    (h : readIx bs = some (ix, r)) : bs = aux_encodeIx ix ++ r := by
  simp only [readIx] at h
  obtain ⟨⟨p, r1⟩, h1, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨na, r2⟩, h2, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨as, r3⟩, h3, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨nd, r4⟩, h4, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨d, r5⟩, h5, h⟩ := aux_bind_some h
  dsimp only at h
  injection h with h1'
  injection h1' with hix hr
  subst hix; subst hr
  have hr0 := aux_readLE_spec h1
  have hr1 := aux_decCompact_spec h2
  obtain ⟨haslen, hr2⟩ := aux_takeN_spec h3
  have hr3 := aux_decCompact_spec h4
  obtain ⟨hdlen, hr4⟩ := aux_takeN_spec h5
  have haccts : (as.map UInt8.toNat).map UInt8.ofNat = as := by
    rw [List.map_map]
    have hfun : (UInt8.ofNat ∘ UInt8.toNat) = id :=
      funext fun x => UInt8.ofNat_toNat
    rw [hfun, List.map_id]
  simp [aux_encodeIx, hr0, hr1, hr2, hr3, hr4, haslen, hdlen, haccts, List.append_assoc]

private theorem aux_readIxs_spec :
    ∀ {ni : Nat} {bs : Bytes} {ixs : List CIx} {r : Bytes},
      readIxs ni bs = some (ixs, r) →
        ixs.length = ni ∧ bs = (ixs.map aux_encodeIx).flatten ++ r
  | 0, bs, ixs, r, h => by
    simp only [readIxs] at h
    injection h with h1
    injection h1 with h2 h3
    subst h2; subst h3
    exact ⟨rfl, by simp⟩
  | ni + 1, bs, ixs, r, h => by
    simp only [readIxs] at h
    obtain ⟨⟨ix, r1⟩, h1, h⟩ := aux_bind_some h
    dsimp only at h
    obtain ⟨⟨ixs', r2⟩, h2, h⟩ := aux_bind_some h
    dsimp only at h
    injection h with h1'
    injection h1' with hixs hr
    subst hixs; subst hr
    have hbs := aux_readIx_spec h1
    obtain ⟨hixslen, hr1⟩ := aux_readIxs_spec h2
    constructor
    · simp [hixslen]
    · simp [hbs, hr1, List.append_assoc]

private def aux_encodeBody (hd : Header) (keys : List Pubkey) (bh : Bytes)
    (ixs : List CIx) : Bytes :=
  encLE 1 hd.numSig ++ encLE 1 hd.numROSigned ++ encLE 1 hd.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map aux_encodeIx).flatten

private theorem aux_decodeBody_spec {bs : Bytes} {hd : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx} {r : Bytes}
    (h : decodeBody bs = some (hd, keys, bh, ixs, r)) :
    bs = aux_encodeBody hd keys bh ixs ++ r := by
  simp only [decodeBody] at h
  obtain ⟨⟨s, r1⟩, h1, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨ros, r2⟩, h2, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨rou, r3⟩, h3, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨nk, r4⟩, h4, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨keys', r5⟩, h5, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨bh', r6⟩, h6, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨ni, r7⟩, h7, h⟩ := aux_bind_some h
  dsimp only at h
  obtain ⟨⟨ixs', r8⟩, h8, h⟩ := aux_bind_some h
  dsimp only at h
  injection h with h1'
  injection h1' with hhd hrest
  injection hrest with hkeys hrest
  injection hrest with hbh hrest
  injection hrest with hixs hr
  subst hhd; subst hkeys; subst hbh; subst hixs; subst hr
  have e1 := aux_readLE_spec h1
  have e2 := aux_readLE_spec h2
  have e3 := aux_readLE_spec h3
  have e4 := aux_decCompact_spec h4
  obtain ⟨hkeyslen, e5⟩ := aux_readKeys_spec h5
  obtain ⟨_, e6⟩ := aux_takeN_spec h6
  have e7 := aux_decCompact_spec h7
  obtain ⟨hixslen, e8⟩ := aux_readIxs_spec h8
  simp [aux_encodeBody, e1, e2, e3, e4, e5, e6, e7, e8, hkeyslen, hixslen,
    List.append_assoc]

private theorem aux_lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨n, r'⟩ := p
    have hr := aux_decCompact_spec hd
    cases n with
    | zero =>
      cases r' with
      | nil =>
        rw [hr]
        rfl
      | cons b r'' => simp [hd] at h
    | succ n => simp [hd] at h

private def aux_encodeMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    aux_encodeBody m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

private theorem aux_decodeMessage_spec {bs : Bytes} {m : Msg}
    (h : decodeMessage bs = .ok m) : bs = aux_encodeMsg m := by
  cases bs with
  | nil =>
    simp only [decodeMessage] at h
    cases h
  | cons b0 r0 =>
    simp only [decodeMessage] at h
    by_cases hb : b0 < 0x80
    · simp only [hb, ite_true] at h
      obtain ⟨⟨versioned, r⟩, h1, h⟩ := aux_except_bind_ok h
      dsimp only at h
      injection h1 with h1'
      injection h1' with hv hr
      subst hv; subst hr
      obtain ⟨⟨hd, keys, bh, ixs, r'⟩, h2, h⟩ := aux_except_bind_ok h
      dsimp only at h
      have hbody := aux_decodeBody_spec (aux_need_spec h2)
      by_cases hr' : r' = []
      · subst hr'
        simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false] at h
        injection h with hm
        subst hm
        simp [aux_encodeMsg, hbody]
      · simp [hr'] at h
        cases h
    · by_cases hb2 : b0 = 0x80
      · simp only [hb, ite_false] at h
        simp only [hb2, ite_true] at h
        obtain ⟨⟨versioned, r⟩, h1, h⟩ := aux_except_bind_ok h
        dsimp only at h
        injection h1 with h1'
        injection h1' with hv hr
        subst hv; subst hr; subst hb2
        obtain ⟨⟨hd, keys, bh, ixs, r'⟩, h2, h⟩ := aux_except_bind_ok h
        dsimp only at h
        have hbody := aux_decodeBody_spec (aux_need_spec h2)
        simp only [ite_true] at h
        obtain ⟨u, h3, h⟩ := aux_except_bind_ok h
        have hr' := aux_lookupsTail_spec h3
        injection h with hm
        subst hm
        simp [aux_encodeMsg, hbody, hr']
      · simp only [hb, ite_false, hb2, ite_false] at h
        cases h

private theorem aux_decodeTx_spec {b : Bytes} {m : Msg}
    (h : decodeTx b = .ok m) :
    ∃ sigs, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ aux_encodeMsg m := by
  simp only [decodeTx] at h
  obtain ⟨⟨ns, r1⟩, h1, h⟩ := aux_except_bind_ok h
  dsimp only at h
  obtain ⟨⟨sigs, r2⟩, h2, h⟩ := aux_except_bind_ok h
  dsimp only at h
  obtain ⟨m', h3, h⟩ := aux_except_bind_ok h
  by_cases hns : ns = m'.header.numSig
  · simp only [hns, ne_eq, not_true_eq_false, ite_false] at h
    injection h with hm
    subst hm
    have e1 := aux_decCompact_spec (aux_need_spec h1)
    obtain ⟨hsiglen, e2⟩ := aux_takeN_spec (aux_need_spec h2)
    have e3 := aux_decodeMessage_spec h3
    refine ⟨sigs, ?_, ?_⟩
    · rw [hsiglen, hns]
    · rw [e1, e2, e3, hns, List.append_assoc]
  · simp [hns] at h
    cases h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := aux_decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := aux_decodeTx_spec h'
  exact ⟨sigs, sigs', aux_encodeMsg m, hlen, hlen', hb, hb'⟩
