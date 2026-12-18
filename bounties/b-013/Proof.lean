import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

private def ErrNZ {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private def NeverErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s, ∃ a s', m s = .ok a s'

private theorem never_errNZ {α : Type} {m : SolanaM α} (h : NeverErr m) : ErrNZ m := by
  intro s c s' herr
  obtain ⟨a, s'', hok⟩ := h s
  rw [hok] at herr; cases herr

private theorem errNZ_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNZ m) (hf : ∀ a, ErrNZ (f a)) : ErrNZ (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c' st => rw [hm_eq] at h; injection h with h1 h2; subst h1; exact hm s c' st hm_eq
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 c s' h

private theorem errNZ_require {cond : Bool} {code : UInt64} (h : code ≠ 0) :
    ErrNZ (SolanaM.require cond code) := by
  intro s c s' herr
  unfold SolanaM.require at herr
  cases cond <;> simp only [SolanaM.pure, SolanaM.fail, Bool.false_eq_true, ↓reduceIte,
      SvmStep.err.injEq] at herr
  · obtain ⟨rfl, -⟩ := herr; exact h
  · cases herr

private theorem errNZ_fail {α : Type} {code : UInt64} (h : code ≠ 0) :
    ErrNZ (SolanaM.fail code : SolanaM α) := by
  intro s c s' herr; cases herr; exact h

private theorem never_pure {α : Type} (a : α) : NeverErr (Pure.pure a : SolanaM α) :=
  fun s => ⟨a, s, rfl⟩

private theorem never_solanaPure {α : Type} (a : α) : NeverErr (SolanaM.pure a) :=
  fun s => ⟨a, s, rfl⟩

private theorem never_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr m) (hf : ∀ a, NeverErr (f a)) : NeverErr (m >>= f) := by
  intro s
  obtain ⟨a, s1, h1⟩ := hm s
  obtain ⟨b, s2, h2⟩ := hf a s1
  refine ⟨b, s2, ?_⟩
  change SolanaM.bind m f s = .ok b s2
  unfold SolanaM.bind; rw [h1]; exact h2

private theorem never_rawLoadU8 (p : Ptr) : NeverErr (rawLoadU8 p) :=
  fun s => ⟨s.readU8 p, s, rfl⟩

private theorem never_rawLoadU64 (p : Ptr) : NeverErr (rawLoadU64 p) :=
  fun s => ⟨s.readU64 p, s, rfl⟩

private theorem never_rawStoreU64 (p v : UInt64) : NeverErr (rawStoreU64 p v) :=
  fun s => ⟨(), s.writeU64 p v, rfl⟩

private theorem never_nextCursor (acc : AccountView) : NeverErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  apply never_bind (never_rawLoadU8 acc); intro dup
  by_cases h : dup == ABI.nonDupMarker
  · simp only [h, ↓reduceIte]
    exact never_bind (never_rawLoadU64 _) (fun _ => never_pure _)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact never_pure _

private theorem never_skip : ∀ (n : Nat) (cursor : Ptr) (rem : UInt64),
    rem.toNat = n → NeverErr (Input.skipAccounts cursor rem)
  | 0, cursor, rem, h => by
      have hrem : rem = 0 := UInt64.toNat_inj.mp (by rw [h]; rfl)
      intro s
      refine ⟨cursor, s, ?_⟩
      unfold Input.skipAccounts
      simp [hrem]
  | n + 1, cursor, rem, h => by
      have hrem : rem ≠ 0 := by
        intro hz; rw [hz] at h; simp at h
      unfold Input.skipAccounts
      simp only [hrem, ↓reduceDIte]
      apply never_bind (never_nextCursor cursor); intro next
      apply never_skip n next (rem - 1)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (by
        apply UInt64.le_iff_toNat_le.mpr; rw [h1, h]; omega), h1, h]
      omega

private theorem errNZ_parse2 (input : Ptr) : ErrNZ (Input.parse2 input) := by
  unfold Input.parse2
  apply errNZ_bind (never_errNZ (never_rawLoadU64 input)); intro n
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (never_errNZ (never_nextCursor _)); intro acc1
  apply errNZ_bind (never_errNZ (never_nextCursor acc1)); intro after1
  apply errNZ_bind (never_errNZ (never_skip _ after1 (n - 2) rfl)); intro after
  apply errNZ_bind (never_errNZ (never_rawLoadU64 after)); intro ixLen
  exact never_errNZ (never_pure _)

private theorem never_isSigner (acc : AccountView) : NeverErr (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  exact never_bind (never_rawLoadU8 _) (fun _ => never_pure _)

private theorem never_isWritable (acc : AccountView) : NeverErr (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  exact never_bind (never_rawLoadU8 _) (fun _ => never_pure _)

private theorem errNZ_requireSigner (acc : AccountView) :
    ErrNZ (AccountView.requireSigner acc) := by
  unfold AccountView.requireSigner
  apply errNZ_bind (never_errNZ (never_isSigner acc)); intro _
  exact errNZ_require (by decide)

private theorem errNZ_requireWritable (acc : AccountView) :
    ErrNZ (AccountView.requireWritable acc) := by
  unfold AccountView.requireWritable
  apply errNZ_bind (never_errNZ (never_isWritable acc)); intro _
  exact errNZ_require (by decide)

private theorem errNZ_requireNonDup (acc : AccountView) :
    ErrNZ (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  apply errNZ_bind (never_errNZ (never_rawLoadU8 acc)); intro _
  exact errNZ_require (by decide)

private theorem never_pubkeyEq (p1 p2 : Ptr) : NeverErr (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  apply never_bind (never_rawLoadU64 p1); intro a0
  apply never_bind (never_rawLoadU64 p2); intro b0
  by_cases h0 : a0 != b0
  · simp only [h0, ↓reduceIte]; exact never_pure _
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    apply never_bind (never_rawLoadU64 _); intro a1
    apply never_bind (never_rawLoadU64 _); intro b1
    by_cases h1 : a1 != b1
    · simp only [h1, ↓reduceIte]; exact never_pure _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      apply never_bind (never_rawLoadU64 _); intro a2
      apply never_bind (never_rawLoadU64 _); intro b2
      by_cases h2 : a2 != b2
      · simp only [h2, ↓reduceIte]; exact never_pure _
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        apply never_bind (never_rawLoadU64 _); intro a3
        apply never_bind (never_rawLoadU64 _); intro b3
        exact never_pure _

private theorem errNZ_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (h : err ≠ 0) :
    ErrNZ (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  apply errNZ_bind (never_errNZ (never_pubkeyEq p1 p2)); intro _
  exact errNZ_require h

private theorem never_pubkeyCopy (dst src : Ptr) : NeverErr (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  apply never_bind (never_rawLoadU64 src); intro _
  apply never_bind (never_rawStoreU64 _ _); intro _
  apply never_bind (never_rawLoadU64 _); intro _
  apply never_bind (never_rawStoreU64 _ _); intro _
  apply never_bind (never_rawLoadU64 _); intro _
  apply never_bind (never_rawStoreU64 _ _); intro _
  apply never_bind (never_rawLoadU64 _); intro _
  exact never_rawStoreU64 _ _

private theorem errNZ_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNZ (reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' h
  unfold reserve at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h

private theorem errNZ_initialize (quota authority : AccountView) (budget perRequest : UInt64) :
    ErrNZ (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  apply errNZ_bind (errNZ_requireSigner quota); intro _
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro version
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (never_errNZ (never_pubkeyCopy _ _)); intro _
  apply errNZ_bind (never_errNZ (never_rawStoreU64 _ _)); intro _
  apply errNZ_bind (never_errNZ (never_rawStoreU64 _ _)); intro _
  apply errNZ_bind (never_errNZ (never_rawStoreU64 _ _)); intro _
  apply errNZ_bind (never_errNZ (never_rawStoreU64 _ _)); intro _
  exact never_errNZ (never_rawStoreU64 _ _)

private theorem errNZ_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    ErrNZ (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro version
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (errNZ_requireKeyEq _ _ _ (by decide)); intro _
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro budget
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro perRequest
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro reserved
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro expected
  apply errNZ_bind (errNZ_reserve budget perRequest reserved expected sequence amount); intro _
  apply errNZ_bind (never_errNZ (never_rawStoreU64 _ _)); intro _
  exact never_errNZ (never_rawStoreU64 _ _)

private theorem errNZ_entrypoint (input : Ptr) : ErrNZ (entrypoint input) := by
  unfold entrypoint
  apply errNZ_bind (never_errNZ (never_rawLoadU64 input)); intro count
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (errNZ_parse2 input); intro parsed
  obtain ⟨quota, authority, ix, programId⟩ := parsed
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (errNZ_requireNonDup quota); intro _
  apply errNZ_bind (errNZ_requireNonDup authority); intro _
  apply errNZ_bind (errNZ_requireWritable quota); intro _
  apply errNZ_bind (errNZ_requireSigner authority); intro _
  apply errNZ_bind (errNZ_requireKeyEq _ _ _ (by decide)); intro _
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro size
  apply errNZ_bind (errNZ_require (by decide)); intro _
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro operation
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro first
  apply errNZ_bind (never_errNZ (never_rawLoadU64 _)); intro second
  by_cases h1 : operation == 1
  · simp only [h1, ↓reduceIte]; exact errNZ_initialize quota authority first second
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : operation == 2
    · simp only [h2, ↓reduceIte]; exact errNZ_reserveQuota quota authority first second
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact errNZ_fail (by decide)

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {r : β} (h : (m >>= f) s = .ok r s') :
    ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok r s' :=
  (bind_ok_iff m f r s s').mp h

private theorem signer_of_ok {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : (AccountView.requireSigner acc) s = .ok u s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s' = s := by
  exact (requireSigner_ok_iff acc Err.missingRequiredSignature s s').mp h

private theorem writable_of_ok {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : (AccountView.requireWritable acc) s = .ok u s') : s' = s := by
  exact ((requireWritable_ok_iff acc Err.invalidAccountData s s').mp h).2

private theorem nondup_of_ok {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : (AccountView.requireNonDup acc) s = .ok u s') : s' = s :=
  ((AccountView.requireNonDup_ok_iff acc Err.invalidAccountData s s').mp h).2

private theorem parse2_ok {input : Ptr} {state s' : SvmState}
    {quota auth : AccountView} {ix : ByteSlice} {pid : Ptr}
    (hcount : state.readU64 input = 2)
    (h : Input.parse2 input state = .ok (quota, auth, ix, pid) s') :
    quota = Input.firstAccount input ∧ s' = state ∧
      AccountView.nextCursor (Input.firstAccount input) state = .ok auth state := by
  unfold Input.parse2 at h
  obtain ⟨n, s1, hn, h⟩ := bind_ok h
  obtain ⟨hnv, hs1⟩ := (rawLoadU64_ok_iff input n state s1).mp hn
  rw [hs1] at h
  obtain ⟨_u, s2, hrq, h⟩ := bind_ok h
  obtain ⟨-, hs2⟩ := (require_ok_iff _ _ () state s2).mp hrq
  rw [hs2] at h
  obtain ⟨acc1, s3, hacc1, h⟩ := bind_ok h
  have hs3 : s3 = state := PureM.nextCursor _ state acc1 s3 hacc1
  rw [hs3] at h hacc1
  obtain ⟨after1, s4, hafter1, h⟩ := bind_ok h
  have hs4 : s4 = state := PureM.nextCursor _ state after1 s4 hafter1
  rw [hs4] at h
  obtain ⟨after, s5, hskip, h⟩ := bind_ok h
  rw [hnv, hcount] at hskip
  have hskip0 : Input.skipAccounts after1 (2 - 2) state = .ok after1 state := by
    unfold Input.skipAccounts; simp
  rw [hskip0] at hskip
  injection hskip with hafter hs5
  rw [← hafter, ← hs5] at h
  obtain ⟨ixLen, s6, hlen, h⟩ := bind_ok h
  obtain ⟨-, hs6⟩ := (rawLoadU64_ok_iff after1 ixLen state s6).mp hlen
  rw [hs6] at h
  obtain ⟨htuple, hs'⟩ := (pure_ok_iff _ (quota, auth, ix, pid) state s').mp h
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨hq, ha, -, -⟩ := htuple
  exact ⟨hq, hs', ha ▸ hacc1⟩

private theorem entrypoint_dispatch {input : Ptr} {state result : SvmState}
    (hok : entrypoint input state = .ok () result) :
    ∃ quota auth first second,
      quota = Input.firstAccount input ∧
      AccountView.nextCursor (Input.firstAccount input) state = .ok auth state ∧
      state.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      (initializeQuota quota auth first second state = .ok () result ∨
       reserveQuota quota auth first second state = .ok () result) := by
  unfold entrypoint at hok
  obtain ⟨count, s1, hcount0, hok⟩ := bind_ok hok
  obtain ⟨hcountv, hs1⟩ := (rawLoadU64_ok_iff input count state s1).mp hcount0
  rw [hs1] at hok
  obtain ⟨_u, s2, hrq, hok⟩ := bind_ok hok
  obtain ⟨hcount, hs2⟩ := (require_ok_iff _ _ () state s2).mp hrq
  rw [hs2] at hok
  have hcount2 : state.readU64 input = 2 := by
    rw [← hcountv]; exact beq_iff_eq.mp hcount
  obtain ⟨⟨quota, auth, ix, pid⟩, s3, hparse, hok⟩ := bind_ok hok
  obtain ⟨hquota, hs3, hnext⟩ := parse2_ok hcount2 hparse
  rw [hs3] at hok
  obtain ⟨_u, s4, hrq, hok⟩ := bind_ok hok
  obtain ⟨-, hs4⟩ := (require_ok_iff _ _ () state s4).mp hrq
  rw [hs4] at hok
  obtain ⟨_u, s5, hnd, hok⟩ := bind_ok hok
  rw [nondup_of_ok hnd] at hok
  obtain ⟨_u, s6, hnd, hok⟩ := bind_ok hok
  rw [nondup_of_ok hnd] at hok
  obtain ⟨_u, s7, hw, hok⟩ := bind_ok hok
  rw [writable_of_ok hw] at hok
  obtain ⟨_u, s8, hs, hok⟩ := bind_ok hok
  obtain ⟨hsigner, hs8⟩ := signer_of_ok hs
  rw [hs8] at hok
  obtain ⟨_u, s9, howner, hok⟩ := bind_ok hok
  obtain ⟨-, hs9⟩ := (requireKeyEq_ok_iff _ _ _ state s9).mp howner
  rw [hs9] at hok
  obtain ⟨size, s10, hsize0, hok⟩ := bind_ok hok
  obtain ⟨-, hs10⟩ := (rawLoadU64_ok_iff _ size state s10).mp hsize0
  rw [hs10] at hok
  obtain ⟨_u, s11, hrq, hok⟩ := bind_ok hok
  obtain ⟨-, hs11⟩ := (require_ok_iff _ _ () state s11).mp hrq
  rw [hs11] at hok
  obtain ⟨operation, s12, hop, hok⟩ := bind_ok hok
  obtain ⟨-, hs12⟩ := (loadU64_ok_iff _ _ operation state s12).mp hop
  rw [hs12] at hok
  obtain ⟨first, s13, hfirst, hok⟩ := bind_ok hok
  obtain ⟨-, hs13⟩ := (loadU64_ok_iff _ _ first state s13).mp hfirst
  rw [hs13] at hok
  obtain ⟨secondv, s14, hsecond, hok⟩ := bind_ok hok
  obtain ⟨-, hs14⟩ := (loadU64_ok_iff _ _ secondv state s14).mp hsecond
  rw [hs14] at hok
  refine ⟨quota, auth, first, secondv, hquota, hnext, hsigner, ?_⟩
  by_cases h1 : (operation == 1) = true
  · simp only [h1, ↓reduceIte] at hok; exact Or.inl hok
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : (operation == 2) = true
    · simp only [h2, ↓reduceIte] at hok; exact Or.inr hok
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      cases hok

private theorem ok_of_runEntry {input : Ptr} {state result : SvmState}
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    entrypoint input state = .ok () result := by
  unfold SolanaM.runEntry at accepted
  cases h : entrypoint input state with
  | ok u s' => cases u; simp only [h, Prod.mk.injEq] at accepted
               obtain ⟨-, rfl⟩ := accepted; rfl
  | err c s' => simp only [h, Prod.mk.injEq] at accepted
                obtain ⟨rfl, -⟩ := accepted
                exact absurd rfl (errNZ_entrypoint input state 0 s' h)

private theorem writes_writeData {quota : AccountView} {off v : UInt64}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have e1 : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr; rw [UInt64.add_assoc]
  have e2 : (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply WritesWithin.weaken _ (WritesWithin.writeDataU64 quota off v (by rw [e1, e2]; omega))
  intro x hx
  unfold inSpan at hx ⊢
  rw [e1, e2] at hx
  simp only [show ((72 : UInt64).toNat) = 72 from rfl,
    show ((8 : UInt64).toNat) = 8 from rfl] at hx ⊢
  omega

private theorem writes_pubkeyCopy {quota auth : AccountView}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr auth)) := by
  have e2 : (AccountView.dataPtr quota + authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 :=
    u64_add_toNat_noWrap (by
      have h8 : authorityOffset.toNat = 8 := rfl
      omega)
  apply WritesWithin.weaken _ (WritesWithin.pubkeyCopy _ _ (by rw [e2]; omega))
  intro x hx
  unfold inSpan at hx ⊢
  rw [e2] at hx
  simp only [show ((72 : UInt64).toNat) = 72 from rfl,
    show ((32 : UInt64).toNat) = 32 from rfl] at hx ⊢
  omega

private theorem pure_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  obtain ⟨total, following⟩ := a
  exact (successfulReservation budget perRequest reserved expected sequence amount
    total following s s' h).2.2.2.2.2.2.2

private theorem writes_initialize {quota auth : AccountView} {budget perRequest : UInt64}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota auth budget perRequest) := by
  unfold initializeQuota
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota)); intro _
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)); intro _
  apply WritesWithin.bind (WritesWithin.require _ _ _); intro _
  apply WritesWithin.bind (WritesWithin.require _ _ _); intro _
  apply WritesWithin.bind (writes_pubkeyCopy hfits); intro _
  apply WritesWithin.bind (writes_writeData hfits (by decide)); intro _
  apply WritesWithin.bind (writes_writeData hfits (by decide)); intro _
  apply WritesWithin.bind (writes_writeData hfits (by decide)); intro _
  apply WritesWithin.bind (writes_writeData hfits (by decide)); intro _
  exact writes_writeData hfits (by decide)

private theorem writes_reserveQuota {quota auth : AccountView} {sequence amount : UInt64}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota auth sequence amount) := by
  unfold reserveQuota
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)); intro _
  apply WritesWithin.bind (WritesWithin.require _ _ _); intro _
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)); intro _
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota budgetOffset)); intro budget
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota perRequestOffset)); intro perRequest
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota reservedOffset)); intro reserved
  apply WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota sequenceOffset)); intro expected
  apply WritesWithin.bind (WritesWithin.of_pureM_any _
    (pure_reserve budget perRequest reserved expected sequence amount)); intro _
  apply WritesWithin.bind (writes_writeData hfits (by decide)); intro _
  exact writes_writeData hfits (by decide)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  obtain ⟨quota, auth, first, secondv, hquota, -, -, hor⟩ :=
    entrypoint_dispatch (ok_of_runEntry accepted)
  rw [← hquota] at fits outside
  have hnot : ¬ inSpan (AccountView.dataPtr quota) 72 addr := by
    unfold inSpan
    simp only [show ((72 : UInt64).toNat) = 72 from rfl]
    rcases outside with h | h <;> omega
  rcases hor with hinit | hres
  · exact WritesWithin.readU8_outside (writes_initialize fits) hinit hnot
  · exact WritesWithin.readU8_outside (writes_reserveQuota fits) hres hnot
