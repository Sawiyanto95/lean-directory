import Geppetto

open LeanSVM in
private theorem toNat_add_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

open LeanSVM in
private theorem readW {s : SvmState} {a b v : UInt64}
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha' : a ≤ 0xFFFFFFFFFFFFFFF7 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hb' : b ≤ 0xFFFFFFFFFFFFFFF7 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hd' : a + 8 ≤ b ∨ b + 8 ≤ a := by
    rcases hd with h1 | h2
    · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [toNat_add_lt (by omega)]; omega))
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [toNat_add_lt (by omega)]; omega))
  exact SvmState.readU64_writeU64_disjoint s a b v hd' ha' hb'

set_option maxHeartbeats 1600000 in
open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Address bounds in Nat form.
  have hT : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hR : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have o40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have o72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have o80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have o88 : ABI.accDataOffset.toNat = 88 := rfl
  have e40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    rw [toNat_add_lt (by omega)]; omega
  have e48 : (target + ABI.accOwnerOffset + 8).toNat = target.toNat + 48 := by
    rw [toNat_add_lt (by omega), e40]; omega
  have e56 : (target + ABI.accOwnerOffset + 16).toNat = target.toNat + 56 := by
    rw [toNat_add_lt (by omega), e40]; omega
  have e64 : (target + ABI.accOwnerOffset + 24).toNat = target.toNat + 64 := by
    rw [toNat_add_lt (by omega), e40]; omega
  have e72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    rw [toNat_add_lt (by omega)]; omega
  have e80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    rw [toNat_add_lt (by omega)]; omega
  have e88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    rw [toNat_add_lt (by omega)]; omega
  have hdisj_nat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      rw [toNat_add_lt (by omega), e40] at h1
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      rw [toNat_add_lt (by omega), e88] at h1
      omega
  -- Peel the checks, as in close_requires_writable_and_no_overflow.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp only [Bool.not_false, ↓reduceIte, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            have hnew : newRec = s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset) := hspec.2.1
            rw [hspec.2.2.2] at h
            -- The rest is eight stores (one conditional). Reduce to a write chain.
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            split at h <;> cases h <;> refine ⟨?_, ?_, ?_, ?_⟩
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
              exact hnew
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
            · intro k hk
              have hk32 : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
              have ex : (target + ABI.accOwnerOffset + k).toNat = target.toNat + 40 + k.toNat := by
                rw [toNat_add_lt (by omega), e40]
              by_cases h24 : 24 ≤ k.toNat
              · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
              · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                by_cases h16 : 16 ≤ k.toNat
                · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                  by_cases h8 : 8 ≤ k.toNat
                  · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                    rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
              exact hnew
            · repeat rw [readW (by omega) (by omega) (by omega)]
              rw [SvmState.readU64_writeU64_same]
            · intro k hk
              have hk32 : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
              have ex : (target + ABI.accOwnerOffset + k).toNat = target.toNat + 40 + k.toNat := by
                rw [toNat_add_lt (by omega), e40]
              by_cases h24 : 24 ≤ k.toNat
              · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
              · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                by_cases h16 : 16 ≤ k.toNat
                · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                  by_cases h8 : 8 ≤ k.toNat
                  · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ _ _ _ (by omega) (by omega)]
                    rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by omega) (by omega) (by omega)]
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
