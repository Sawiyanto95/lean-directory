import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- Same-address round trip at every width, including U16 (which the
  -- library's coherence theorems do not cover).
  have roundtrip : ∀ (w : Width) (mem : Mem) (addr val : Nat),
      readByWidth (writeByWidth mem addr (val % 2 ^ (w.bytes * 8)) w) addr w
        = val % 2 ^ (w.bytes * 8) := by
    intro w mem addr val
    cases w with
    | byte =>
      exact readU8_writeU8_same mem addr _ (Nat.mod_lt _ (by decide))
    | half =>
      show readU16 (writeU16 mem addr (val % 2 ^ (2 * 8))) addr = val % 2 ^ (2 * 8)
      unfold readU16
      show (writeU16 mem addr (val % 2 ^ (2 * 8))).read addr % 256
          + (writeU16 mem addr (val % 2 ^ (2 * 8))).read (addr + 1) % 256 * 0x100
        = val % 2 ^ (2 * 8)
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    | word =>
      exact readU32_writeU32_same mem addr _ (Nat.mod_lt _ (by decide))
    | dword =>
      exact readU64_writeU64_same mem addr _ (Nat.mod_lt _ (by decide))
  generalize haddr : effectiveAddr (s.regs.get dst) off = addr
  rw [haddr] at writable sameAddr
  -- A writable data region is also a readable data region.
  have hRange : s.regions.containsRange addr w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hcond⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hcond ⊢
    exact ⟨hcond.1.1, hcond.2⟩
  -- The store passes its writable check, so it only updates memory and pc.
  have hstx : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w,
               pc := s.pc + 1 } := by
    unfold step
    dsimp only
    rw [haddr, writable, if_pos rfl]
  rw [hstx]
  -- Registers and regions are unchanged by the store, so the load computes
  -- the same address and passes its range check.
  have hldx : step (.ldx w dst' src' off')
        { s with mem := writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w,
                 pc := s.pc + 1 } =
      { s with mem := writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w,
               pc := s.pc + 1 + 1,
               regs := s.regs.set dst'
                 (readByWidth (writeByWidth s.mem addr
                   (s.regs.get src % 2 ^ (w.bytes * 8)) w) addr w) } := by
    unfold step
    dsimp only
    rw [sameAddr, hRange, if_pos rfl]
  rw [hldx]
  show (s.regs.set dst'
      (readByWidth (writeByWidth s.mem addr (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        addr w)).get dst' = s.regs.get src % 2 ^ (w.bytes * 8)
  rw [RegFile.get_set_self _ _ _ notFp, roundtrip]
