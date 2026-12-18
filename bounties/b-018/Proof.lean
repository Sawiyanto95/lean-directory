import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

/-- Invariant carried through a run of votes: distinct approvals, disjoint from
    rejections, every approver holds the vote permission, and an approved
    status already implies the threshold is met. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_approved_eq {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalApprove ms q member now = .ok q') :
    q'.approved = insertKeySorted member q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_approved_eq {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') :
    q'.approved = removeKey member q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      rfl
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') :
    ∀ ts, q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active _ =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts happ
      dsimp only at happ
      split at happ
      · cases happ
      · cases happ
  | _ => rw [hst] at h; cases h

private theorem create_inv {ms : Multisig} {multisigKey creator : Pubkey}
    {txIndex : Nat} {created : Int} {p0 : Proposal}
    (h : proposalCreate ms multisigKey creator txIndex false created = .ok p0) :
    VoteInv ms p0 := by
  unfold proposalCreate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem inv_step {ms : Multisig} {q q' : Proposal}
    {v : Bool × Pubkey × Int} (hinv : VoteInv ms q)
    (h : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) = .ok q') :
    VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, -⟩ := hinv
  cases hb : v.1 with
  | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      have hpres := proposalReject_preserves_disjoint_and_nodup
        ms q q' v.2.1 v.2.2 hndA hndR hdisj h
      refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
      · intro k hk
        rw [reject_approved_eq h] at hk
        exact hvote k (mem_removeKey_imp v.2.1 k q.approved hk)
      · intro ts happ
        exact absurd happ (reject_not_approved h ts)
  | true =>
      simp only [hb, ↓reduceIte] at h
      have hpres := proposalApprove_preserves_disjoint_and_nodup
        ms q q' v.2.1 v.2.2 hndA hndR hdisj h
      refine ⟨hpres.1, hpres.2.1, hpres.2.2, ?_, ?_⟩
      · intro k hk
        rw [approve_approved_eq h] at hk
        rw [mem_insertKeySorted] at hk
        cases hk with
        | inl hkm =>
            subst hkm
            exact (proposalApprove_requires_vote ms q q' v.2.1 v.2.2 h).2
        | inr hka => exact hvote k hka
      · intro ts happ
        exact proposalApprove_approved_implies_threshold
          ms q q' v.2.1 v.2.2 ts h happ

private theorem inv_run (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q q' : Proposal),
      VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok q' →
      VoteInv ms q' := by
  intro votes
  induction votes with
  | nil =>
      intro q q' hinv h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hinv
  | cons v vs ih =>
      intro q q' hinv h
      rw [List.foldlM_cons] at h
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                     else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
          simp only [hstep] at h
          change Except.error e = Except.ok q' at h
          cases h
      | ok q1 =>
          simp [hstep] at h
          exact ih q1 q' (inv_step hinv hstep) h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv := inv_run ms votes p0 p (create_inv hcreate) hrun
  obtain ⟨hnd, -, -, hvote, hthr⟩ := hinv
  exact ⟨hnd, hvote, hthr ts happ⟩
