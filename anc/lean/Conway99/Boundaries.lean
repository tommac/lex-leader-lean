/-
Conway99.Boundaries — the results added for the paper on verified lex-leader
symmetry breaking, on top of `LexLeader.lean`, `GradedInvariant.lean` and
`Group.lean`.

  * `one_mem_of_mul_closed`, `inv_mem_of_mul_closed` — a finite nonempty set
    of permutations closed under composition contains the identity and all
    inverses, so the closure hypothesis of `lexLeader_sound` says exactly
    that `S` is a group.
  * `invariance_cannot_be_dropped` — without invariance of the constraint,
    adding a single lex-leader constraint can make a satisfiable constraint
    unsatisfiable.
  * `mixed_orders_unsound` — two comparison orders in one instance are
    unsound, even for an invariant constraint and the group of order 2.
  * `wreath_lexLeader_equisat` — the main theorem instantiated at the edge-slot
    action of the wreath group S₂ ≀ S₇ on the 3,486 edge slots, for EVERY
    numbering of the slots by `Fin 3486`.
-/
import Mathlib
import Conway99.LexLeader
import Conway99.GradedInvariant
import Conway99.Group

namespace Conway99

variable {n m : ℕ}

/-! ### The closure hypothesis is the group hypothesis -/

theorem pow_succ_mem_of_mul_closed {S : Finset (Equiv.Perm (Fin n))}
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) {p : Equiv.Perm (Fin n)} (hp : p ∈ S) :
    ∀ k : ℕ, p ^ (k + 1) ∈ S := by
  intro k
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ]
    exact hmul _ ih _ hp

/-- A nonempty composition-closed set of permutations of a finite type
contains the identity. -/
theorem one_mem_of_mul_closed {S : Finset (Equiv.Perm (Fin n))} (hne : S.Nonempty)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) : (1 : Equiv.Perm (Fin n)) ∈ S := by
  obtain ⟨p, hp⟩ := hne
  have hpos := orderOf_pos p
  obtain ⟨k, hk⟩ : ∃ k, orderOf p = k + 1 := ⟨orderOf p - 1, by omega⟩
  have h := pow_succ_mem_of_mul_closed hmul hp k
  rwa [← hk, pow_orderOf_eq_one] at h

/-- ... and every inverse: the hypotheses of `lexLeader_sound` on `S` say
precisely that `S` is a subgroup.  ("Inverses are not needed" is true but
costs nothing: they come for free.) -/
theorem inv_mem_of_mul_closed {S : Finset (Equiv.Perm (Fin n))}
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) {p : Equiv.Perm (Fin n)} (hp : p ∈ S) :
    p⁻¹ ∈ S := by
  have hpos := orderOf_pos p
  rcases Nat.lt_or_ge 1 (orderOf p) with h1 | h1
  · obtain ⟨k, hk⟩ : ∃ k, orderOf p - 1 = k + 1 := ⟨orderOf p - 2, by omega⟩
    have h := pow_succ_mem_of_mul_closed hmul hp k
    rw [← hk] at h
    have hinv : p⁻¹ = p ^ (orderOf p - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hpos,
        pow_orderOf_eq_one]
    rwa [hinv]
  · have hp1 : p = 1 := orderOf_eq_one_iff.mp (by omega)
    subst hp1
    simpa using hp

/-! ### Two hypotheses that cannot be dropped

Both examples live on two positions with `S = {1, τ}`, `τ` the transposition. -/

/-- The transposition of the two positions. -/
def τ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem S₂_mul_closed :
    ∀ p ∈ ({1, τ₂} : Finset (Equiv.Perm (Fin 2))),
      ∀ q ∈ ({1, τ₂} : Finset (Equiv.Perm (Fin 2))),
        p * q ∈ ({1, τ₂} : Finset (Equiv.Perm (Fin 2))) := by
  decide

/-- **Invariance cannot be dropped.**  The constraint "the assignment is
(true, false)" is satisfiable, but not together with the single lex-leader
constraint for `τ`, which keeps only (false, true) of that orbit. -/
theorem invariance_cannot_be_dropped :
    (∃ x : Fin 2 → Bool, x = ![true, false]) ∧
      ¬ ∃ y : Fin 2 → Bool, y = ![true, false] ∧ LexLe y (permApply τ₂ y) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro ⟨y, rfl, h⟩
  rcases h with h | ⟨i, hx, hy, hp⟩
  · have := congrFun h 0
    simp [permApply, τ₂] at this
  · fin_cases i
    · simp at hx
    · have := hp 0 (by decide)
      simp [permApply, τ₂] at this

/-- The constraint "the two positions differ", invariant under `{1, τ}`. -/
def Differ (x : Fin 2 → Bool) : Prop := x 0 ≠ x 1

theorem differ_sInvariant : SInvariant ({1, τ₂} : Finset (Equiv.Perm (Fin 2))) Differ := by
  intro p hp x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · simpa using hx
  · simp only [Differ, permApply, τ₂, Equiv.swap_apply_left, Equiv.swap_apply_right] at hx ⊢
    exact fun h => hx h.symm

/-- **Two comparison orders in one instance are unsound.**  `Differ` is
satisfiable and `{1, τ}`-invariant.  The lex-leader constraint for `τ` under
the identity order keeps only (false, true); under the reversed order `o = τ`
it keeps only (true, false).  Imposing both leaves nothing.  Each order on its
own is sound (`lexLeader_mixed_equisat_order`). -/
theorem mixed_orders_unsound :
    (∃ x, Differ x) ∧
      ¬ ∃ y, Differ y ∧
        LexLe (permApply 1 y) (permApply (τ₂ * 1) y) ∧
        LexLe (permApply τ₂ y) (permApply (τ₂ * τ₂) y) := by
  refine ⟨⟨![false, true], by simp [Differ]⟩, ?_⟩
  rintro ⟨y, hd, h1, h2⟩
  simp only [Differ] at hd
  have hτ : τ₂ * τ₂ = 1 := by decide
  rw [hτ] at h2
  simp only [mul_one, permApply_one] at h1 h2
  rcases h1 with h1 | ⟨i, hx, hy, hp⟩
  · exact hd (by simpa [permApply, τ₂] using congrFun h1 0)
  rcases h2 with h2 | ⟨j, hx', hy', hp'⟩
  · exact hd (by simpa [permApply, τ₂] using (congrFun h2 0).symm)
  fin_cases i <;> fin_cases j <;> simp_all [permApply, τ₂]

/-! ### The instantiation at the wreath group -/

/-- The wreath element `(π, s)` acting on positions `Fin 3486` through a
numbering `e` of the edge slots (`card_edgeSlot` forces `m = 3486`). -/
noncomputable def wreathPos (e : EdgeSlot ≃ Fin m) (π : Equiv.Perm (Fin 7))
    (s : Fin 7 → Bool) : Equiv.Perm (Fin m) :=
  e.permCongr (edgeSlotPerm π s)

/-- The wreath elements as a set of position permutations.  (`sigmaEquiv_injective2`
shows that the 645,120 pairs `(π, s)` act differently on the 14 neighbours; the
cardinality of this set is not needed and not proved.) -/
noncomputable def wreathSet (e : EdgeSlot ≃ Fin m) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter fun p => ∃ π s, wreathPos e π s = p

theorem edgeSlotPerm_mul (π₁ π₂ : Equiv.Perm (Fin 7)) (s₁ s₂ : Fin 7 → Bool) :
    edgeSlotPerm π₁ s₁ * edgeSlotPerm π₂ s₂ =
      edgeSlotPerm (π₁ * π₂) (fun a => xor (s₂ a) (s₁ (π₂ a))) :=
  Equiv.ext fun q => edgeSlotPerm_comp π₁ π₂ s₁ s₂ q

theorem wreathPos_mul (e : EdgeSlot ≃ Fin m) (π₁ π₂ : Equiv.Perm (Fin 7))
    (s₁ s₂ : Fin 7 → Bool) :
    wreathPos e π₁ s₁ * wreathPos e π₂ s₂ =
      wreathPos e (π₁ * π₂) (fun a => xor (s₂ a) (s₁ (π₂ a))) := by
  unfold wreathPos
  rw [← edgeSlotPerm_mul]
  ext x
  simp [Equiv.permCongr_apply]

theorem mem_wreathSet (e : EdgeSlot ≃ Fin m) (p : Equiv.Perm (Fin m)) :
    p ∈ wreathSet e ↔ ∃ π s, wreathPos e π s = p := by
  classical
  simp only [wreathSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem wreathSet_nonempty (e : EdgeSlot ≃ Fin m) : (wreathSet e).Nonempty :=
  ⟨wreathPos e 1 fun _ => false, (mem_wreathSet e _).mpr ⟨1, _, rfl⟩⟩

theorem wreathSet_mul_closed (e : EdgeSlot ≃ Fin m) :
    ∀ p ∈ wreathSet e, ∀ q ∈ wreathSet e, p * q ∈ wreathSet e := by
  intro p hp q hq
  obtain ⟨π₁, s₁, rfl⟩ := (mem_wreathSet e p).mp hp
  obtain ⟨π₂, s₂, rfl⟩ := (mem_wreathSet e q).mp hq
  rw [wreathPos_mul]
  exact (mem_wreathSet e _).mpr ⟨_, _, rfl⟩

/-- **The theorem the Conway-99 instances use, with no free set `S`.**  For
any numbering `e` of the 3,486 edge slots, any comparison order `o`, any
constraint `C` preserved by every wreath element, and any list of
(wreath element, window length) pairs: adding the corresponding lex-leader
constraints preserves satisfiability exactly. -/
theorem wreath_lexLeader_equisat (e : EdgeSlot ≃ Fin m) (o : Equiv.Perm (Fin m))
    (C : (Fin m → Bool) → Prop)
    (hC : ∀ π s x, C x → C (permApply (wreathPos e π s) x))
    (cons : List ((Equiv.Perm (Fin 7) × (Fin 7 → Bool)) × ℕ)) :
    (∃ x, C x) ↔
      ∃ y, C y ∧ ∀ c ∈ cons,
        PrefixLexLe c.2 (permApply o y) (permApply (wreathPos e c.1.1 c.1.2 * o) y) := by
  have key := lexLeader_mixed_equisat_order o (wreathSet e) (wreathSet_nonempty e)
    (wreathSet_mul_closed e) C
    (by
      intro p hp x hx
      obtain ⟨π, s, rfl⟩ := (mem_wreathSet e p).mp hp
      exact hC π s x hx)
    (cons.map fun c => (wreathPos e c.1.1 c.1.2, c.2))
    (by
      intro c hc
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
      exact (mem_wreathSet e _).mpr ⟨_, _, rfl⟩)
  rw [key]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, fun c hc => h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨y, hy, fun c hc => ?_⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact h c' hc'

end Conway99
