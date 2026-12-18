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
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r ∧ n < 256 ^ w := by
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
    constructor
    · rw [hbs, ← h2, aux_encLE_decLE w k hklen]
    · rw [← h2]
      have hlt := aux_decLE_lt k
      rwa [hklen] at hlt

private theorem aux_done_spec {a op : Op} {r : Bytes} (h : done a r = some op) :
    r = [] ∧ a = op := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, by injection h⟩
  · cases h

private theorem aux_done_esc_spec {a op : EscOp} {r : Bytes} (h : done a r = some op) :
    r = [] ∧ a = op := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, by injection h⟩
  · cases h

private theorem aux_bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ a, o = some a ∧ f a = some y := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem aux_decodeOptKey_spec {bs : Bytes} {k : Option Pubkey} {r : Bytes}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  cases bs with
  | nil => simp [decodeOptKey] at h
  | cons b r0 =>
    by_cases hb : b = 0 ∨ b = 1
    · rcases hb with rfl | rfl
      · simp only [decodeOptKey] at h
        injection h with h1
        injection h1 with h2 h3
        exact Or.inl ⟨h2.symm, by rw [h3]⟩
      · simp only [decodeOptKey] at h
        cases ht : takeN 32 r0 with
        | none => simp [ht] at h
        | some p =>
          obtain ⟨key, r'⟩ := p
          simp only [ht, Option.map_some] at h
          injection h with h1
          injection h1 with h2 h3
          obtain ⟨hklen, hr0⟩ := aux_takeN_spec ht
          exact Or.inr ⟨key, h2.symm, hklen, by rw [hr0, h3]⟩
    · simp only [decodeOptKey] at h
      split at h <;> simp_all

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeSystem] at h
    | cons b r =>
      cases r with
      | nil => simp [decodeSystem] at h
      | cons b2 r =>
        cases r with
        | nil => simp [decodeSystem] at h
        | cons b3 r =>
          cases r with
          | nil => simp [decodeSystem] at h
          | cons b4 r =>
            by_cases hb : b = 2 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
              simp only [decodeSystem] at h
              obtain ⟨⟨n, r1⟩, h1, h⟩ := aux_bind_some h
              change done (.sysTransfer n) r1 = some op at h
              obtain ⟨rfl, rfl⟩ := aux_done_spec h
              obtain ⟨hr, hn⟩ := aux_readLE_spec h1
              refine ⟨rfl, ?_, ?_⟩
              · show n < 2 ^ 64
                have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
                omega
              · simp [encodeOp, hr]
            · simp only [decodeSystem] at h
              split at h <;> simp_all
  | token =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeToken] at h
    | cons b r =>
      by_cases hb : b = 3 ∨ b = 12 ∨ b = 4 ∨ b = 13 ∨ b = 6 ∨ b = 9 ∨ b = 8 ∨ b = 15
      · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [decodeToken] at h
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change done (.tokTransfer a) r1 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            omega
          · simp [encodeOp, hr]
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change (do let (d', r') ← readLE 1 r1; done (.tokTransferChecked a d') r') = some op at h
          obtain ⟨⟨d', r2⟩, h2, h⟩ := aux_bind_some h
          change done (.tokTransferChecked a d') r2 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          obtain ⟨hr1, hd⟩ := aux_readLE_spec h2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ d' < 2 ^ 8
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            have h8 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
            omega
          · simp [encodeOp, hr, hr1]
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change done (.tokApprove a) r1 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            omega
          · simp [encodeOp, hr]
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change (do let (d', r') ← readLE 1 r1; done (.tokApproveChecked a d') r') = some op at h
          obtain ⟨⟨d', r2⟩, h2, h⟩ := aux_bind_some h
          change done (.tokApproveChecked a d') r2 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          obtain ⟨hr1, hd⟩ := aux_readLE_spec h2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ d' < 2 ^ 8
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            have h8 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
            omega
          · simp [encodeOp, hr, hr1]
        · obtain ⟨⟨t, r1⟩, h1, h⟩ := aux_bind_some h
          change (do let (k, r') ← decodeOptKey r1; done (.tokSetAuthority t k) r') = some op at h
          obtain ⟨⟨kk, r2⟩, h2, h⟩ := aux_bind_some h
          change done (.tokSetAuthority t kk) r2 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ht⟩ := aux_readLE_spec h1
          have h8 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
          rcases aux_decodeOptKey_spec h2 with ⟨rfl, hr1⟩ | ⟨key, rfl, hklen, hr1⟩
          · refine ⟨rfl, ?_, ?_⟩
            · show t < 2 ^ 8 ∧ ∀ key, (none : Option Pubkey) = some key → key.length = 32
              constructor
              · omega
              · intro key hkey; cases hkey
            · simp [encodeOp, hr, hr1]
          · refine ⟨rfl, ?_, ?_⟩
            · show t < 2 ^ 8 ∧ ∀ key', (some key : Option Pubkey) = some key' → key'.length = 32
              constructor
              · omega
              · intro key' hkey
                injection hkey with hkey
                rw [← hkey]; exact hklen
            · simp [encodeOp, hr, hr1]
        · obtain ⟨rfl, rfl⟩ := aux_done_spec h
          exact ⟨rfl, trivial, rfl⟩
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change done (.tokBurn a) r1 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            omega
          · simp [encodeOp, hr]
        · obtain ⟨⟨a, r1⟩, h1, h⟩ := aux_bind_some h
          change (do let (d', r') ← readLE 1 r1; done (.tokBurnChecked a d') r') = some op at h
          obtain ⟨⟨d', r2⟩, h2, h⟩ := aux_bind_some h
          change done (.tokBurnChecked a d') r2 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, ha⟩ := aux_readLE_spec h1
          obtain ⟨hr1, hd⟩ := aux_readLE_spec h2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ d' < 2 ^ 8
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            have h8 : (256 : Nat) ^ 1 = 2 ^ 8 := rfl
            omega
          · simp [encodeOp, hr, hr1]
      · simp only [decodeToken] at h
        split at h <;> simp_all
  | computeBudget =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeComputeBudget] at h
    | cons b r =>
      by_cases hb : b = 2 ∨ b = 3
      · rcases hb with rfl | rfl <;> simp only [decodeComputeBudget] at h
        · obtain ⟨⟨u, r1⟩, h1, h⟩ := aux_bind_some h
          change done (.cuLimit u) r1 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, hu⟩ := aux_readLE_spec h1
          refine ⟨rfl, ?_, ?_⟩
          · show u < 2 ^ 32
            have h32 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
            omega
          · simp [encodeOp, hr]
        · obtain ⟨⟨p, r1⟩, h1, h⟩ := aux_bind_some h
          change done (.cuPrice p) r1 = some op at h
          obtain ⟨rfl, rfl⟩ := aux_done_spec h
          obtain ⟨hr, hp⟩ := aux_readLE_spec h1
          refine ⟨rfl, ?_, ?_⟩
          · show p < 2 ^ 64
            have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
            omega
          · simp [encodeOp, hr]
      · simp only [decodeComputeBudget] at h
        split at h <;> simp_all
  | escrow =>
    simp only [decodeOp] at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.map_some] at h
      injection h with h
      subst h
      cases d with
      | nil => simp [decodeEsc] at he
      | cons b r =>
        by_cases hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ (b = 3 ∧ r = []) ∨ (b = 4 ∧ r = []) ∨ b = 5
        · rcases hb with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl <;>
            simp only [decodeEsc] at he
          · obtain ⟨⟨a, r1⟩, h1, he⟩ := aux_bind_some he
            change done (.openEscrow a) r1 = some e at he
            obtain ⟨rfl, rfl⟩ := aux_done_esc_spec he
            obtain ⟨halen, hr⟩ := aux_takeN_spec h1
            refine ⟨rfl, ?_, ?_⟩
            · show a.length = 284; exact halen
            · simp [encodeOp, hr]
          · obtain ⟨⟨hh, r1⟩, h1, he⟩ := aux_bind_some he
            change done (.commit hh) r1 = some e at he
            obtain ⟨rfl, rfl⟩ := aux_done_esc_spec he
            obtain ⟨hhlen, hr⟩ := aux_takeN_spec h1
            refine ⟨rfl, ?_, ?_⟩
            · show hh.length = 32; exact hhlen
            · simp [encodeOp, hr]
          · obtain ⟨⟨ph, r1⟩, h1, he⟩ := aux_bind_some he
            change (do
              let (pay, r') ← takeN 32 r1
              let (salt, r') ← takeN 32 r'
              let (n, r') ← readLE 4 r'
              let (proof, r') ← takeN n r'
              let (pv, r') ← takeN 105 r'
              done (.release ph pay salt proof pv) r') = some e at he
            obtain ⟨⟨pay, r2⟩, h2, he⟩ := aux_bind_some he
            change (do
              let (salt, r') ← takeN 32 r2
              let (n, r') ← readLE 4 r'
              let (proof, r') ← takeN n r'
              let (pv, r') ← takeN 105 r'
              done (.release ph pay salt proof pv) r') = some e at he
            obtain ⟨⟨salt, r3⟩, h3, he⟩ := aux_bind_some he
            change (do
              let (n, r') ← readLE 4 r3
              let (proof, r') ← takeN n r'
              let (pv, r') ← takeN 105 r'
              done (.release ph pay salt proof pv) r') = some e at he
            obtain ⟨⟨n, r4⟩, h4, he⟩ := aux_bind_some he
            change (do
              let (proof, r') ← takeN n r4
              let (pv, r') ← takeN 105 r'
              done (.release ph pay salt proof pv) r') = some e at he
            obtain ⟨⟨proof, r5⟩, h5, he⟩ := aux_bind_some he
            change (do
              let (pv, r') ← takeN 105 r5
              done (.release ph pay salt proof pv) r') = some e at he
            obtain ⟨⟨pv, r6⟩, h6, he⟩ := aux_bind_some he
            change done (.release ph pay salt proof pv) r6 = some e at he
            obtain ⟨rfl, rfl⟩ := aux_done_esc_spec he
            obtain ⟨hphlen, hr⟩ := aux_takeN_spec h1
            obtain ⟨hpaylen, hr1⟩ := aux_takeN_spec h2
            obtain ⟨hsaltlen, hr2⟩ := aux_takeN_spec h3
            obtain ⟨hr3, hn⟩ := aux_readLE_spec h4
            obtain ⟨hprooflen, hr4⟩ := aux_takeN_spec h5
            obtain ⟨hpvlen, hr5⟩ := aux_takeN_spec h6
            refine ⟨rfl, ?_, ?_⟩
            · show ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧
                proof.length < 2 ^ 32 ∧ pv.length = 105
              have h32 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
              exact ⟨hphlen, hpaylen, hsaltlen, by omega, hpvlen⟩
            · simp [encodeOp, hr, hr1, hr2, hr3, hr4, hr5, hprooflen]
          · injection he with he
            subst he
            exact ⟨rfl, trivial, rfl⟩
          · injection he with he
            subst he
            exact ⟨rfl, trivial, rfl⟩
          · obtain ⟨⟨kk, r1⟩, h1, he⟩ := aux_bind_some he
            change done (.rotateAttestor kk) r1 = some e at he
            obtain ⟨rfl, rfl⟩ := aux_done_esc_spec he
            obtain ⟨hklen, hr⟩ := aux_takeN_spec h1
            refine ⟨rfl, ?_, ?_⟩
            · show kk.length = 32; exact hklen
            · simp [encodeOp, hr]
        · simp only [decodeEsc] at he
          split at he <;> simp_all
  | ata =>
    simp only [decodeOp] at h
    cases d with
    | nil => simp [decodeAta] at h
    | cons b r =>
      by_cases hb : b = 1 ∧ r = []
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [decodeAta] at h
        injection h with h
        subst h
        exact ⟨rfl, trivial, rfl⟩
      · simp only [decodeAta] at h
        split at h <;> simp_all
  | memo =>
    simp only [decodeOp] at h
    injection h with h
    subst h
    exact ⟨rfl, trivial, rfl⟩
