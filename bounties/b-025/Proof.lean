import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h : p.shares = 0
  · -- First deposit: reserves are empty, minted shares are sqrt (a0 * a1),
    -- and burning all of them pays m * a / m ≤ a.
    obtain ⟨hr0, hr1⟩ := hempty h
    simp only [addLiq, removeLiq, h, hr0, hr1, ite_true, Nat.zero_add,
      Nat.min_self]
    constructor <;> apply Nat.div_le_of_le_mul <;>
      exact Nat.le_refl _
  · -- Later deposit: minted m ≤ a * shares / r for each side, so
    -- m * r ≤ a * shares, which gives m * (r + a) ≤ a * (shares + m).
    have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ a0 * p.shares := by
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
          ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _)
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ a1 * p.shares := by
      calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
          ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _)
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    simp only [addLiq, removeLiq, h, ite_false]
    generalize min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m at hm0 hm1 ⊢
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    rw [hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      calc m * (p.r0 + a0) = m * p.r0 + a0 * m := by
            rw [Nat.mul_add, Nat.mul_comm m a0]
        _ ≤ a0 * p.shares + a0 * m := Nat.add_le_add_right hm0 _
        _ = (p.shares + m) * a0 := by
            rw [Nat.add_mul, Nat.mul_comm p.shares a0, Nat.mul_comm m a0]
    · apply Nat.div_le_of_le_mul
      calc m * (p.r1 + a1) = m * p.r1 + a1 * m := by
            rw [Nat.mul_add, Nat.mul_comm m a1]
        _ ≤ a1 * p.shares + a1 * m := Nat.add_le_add_right hm1 _
        _ = (p.shares + m) * a1 := by
            rw [Nat.add_mul, Nat.mul_comm p.shares a1, Nat.mul_comm m a1]
