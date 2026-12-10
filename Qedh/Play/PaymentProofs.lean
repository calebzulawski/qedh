import Qedh.Rules.CR106PaymentProofs
import Qedh.Play

namespace Qedh.Payment

private abbrev Supply := Option Ref × List Mana
private abbrev Feasible (needs : List (Option Mana)) (sources : List Supply) :=
  ∃ p, Assignment needs sources p

/-- Reordering the list of supplies preserves the same assignment receipt. -/
theorem Assignment.reorder {needs xs p} (paid : Assignment needs xs p)
    {ys} (order : xs.Perm ys) : Assignment needs ys p := by
  induction paid generalizing ys with
  | nil => exact .nil _
  | unit s m available produces accepts _ ih =>
    exact .unit s m (order.mem_iff.mp available) produces accepts (ih (order.erase s))

/-- Extra available sources can be left unused by an existing assignment. -/
theorem Assignment.weaken {needs xs p} (paid : Assignment needs xs p)
    {ys} (more : xs.Sublist ys) : Assignment needs ys p := by
  induction paid generalizing ys with
  | nil => exact .nil _
  | unit s m available produces accepts _ ih =>
    exact .unit s m (more.subset available) produces accepts (ih (more.erase s))

private theorem Feasible.reorder {needs xs ys} (paid : Feasible needs xs) (order : xs.Perm ys) :
    Feasible needs ys := by
  obtain ⟨p,h⟩ := paid
  exact ⟨p,h.reorder order⟩

private theorem feasible_needs_cons {symbol needs sources} :
    Feasible (symbol :: needs) sources ↔ ∃ s ∈ sources, ∃ m ∈ s.2,
      (symbol = none ∨ symbol = some m) ∧ Feasible needs (sources.erase s) := by
  constructor
  · rintro ⟨p,paid⟩
    cases paid with
    | unit s m available produces accepts following =>
      exact ⟨s,available,m,produces,accepts,_,following⟩
  · rintro ⟨s,available,m,produces,accepts,p,following⟩
    exact ⟨_,.unit s m available produces accepts following⟩

private theorem erase_later (head used : Supply) (tail : List Supply) (member : used ∈ tail) :
    ((head :: tail).erase used).Perm (head :: tail.erase used) := by
  by_cases same : head = used
  · subst head; simpa using List.perm_cons_erase member
  · simp [same]

private def floating (m : Mana) : Supply := (none,[m])

/-- For feasibility a source can be omitted or committed to one of its units.
Moving that unit into the pool can change the concrete receipt. -/
private theorem commit_source (needs : List (Option Mana)) (src : Supply) (others : List Supply) :
    Feasible needs (src :: others) ↔ Feasible needs others ∨
      ∃ m ∈ src.2, Feasible needs (floating m :: others) := by
  induction needs generalizing others with
  | nil => exact ⟨fun _ => .inl ⟨_,.nil _⟩,fun _ => ⟨_,.nil _⟩⟩
  | cons symbol rest ih =>
    constructor
    · intro feasible
      obtain ⟨used,member,m,produces,accepts,tail⟩ := feasible_needs_cons.mp feasible
      by_cases first : used = src
      · subst used
        refine .inr ⟨m,produces,feasible_needs_cons.mpr ⟨floating m,List.mem_cons_self,m,by simp [floating],accepts,?_⟩⟩
        simpa using tail
      · have later := (List.mem_cons.mp member).resolve_left first
        have restPaid := tail.reorder (erase_later src used others later)
        rcases (ih _).mp restPaid with skipped | ⟨output,allowed,fixed⟩
        · exact .inl (feasible_needs_cons.mpr ⟨used,later,m,produces,accepts,skipped⟩)
        · refine .inr ⟨output,allowed,feasible_needs_cons.mpr
            ⟨used,List.mem_cons_of_mem _ later,m,produces,accepts,?_⟩⟩
          exact fixed.reorder (erase_later _ used others later).symm
    · rintro (⟨p,skipped⟩ | ⟨output,allowed,fixed⟩)
      · exact ⟨p,skipped.weaken ((List.Sublist.refl others).cons src)⟩
      · obtain ⟨used,member,m,produces,accepts,tail⟩ := feasible_needs_cons.mp fixed
        by_cases first : used = floating output
        · subst used
          have same : m = output := by simpa [floating] using produces
          subst m
          exact feasible_needs_cons.mpr ⟨src,List.mem_cons_self,output,allowed,accepts,by simpa using tail⟩
        · have later := (List.mem_cons.mp member).resolve_left first
          have fixedTail := tail.reorder (erase_later _ used others later)
          have restPaid := (ih _).mpr (.inr ⟨output,allowed,fixedTail⟩)
          exact feasible_needs_cons.mpr ⟨used,List.mem_cons_of_mem _ later,m,produces,accepts,
            restPaid.reorder (erase_later src used others later).symm⟩

/-- CR 118.3 and 601.2g–h. The planner can produce a receipt exactly when
the independent-source affordability relation has a derivation. -/
theorem choose_iff_canFund (cost : Cost) (pool : List Mana) (sources : List (Option Ref × List Mana)) :
    (choose? (cost.exact.map some ++ List.replicate cost.generic none)
      (pool.map (fun m => (none,[m])) ++ sources)).isSome ↔ CanFund cost pool (sources.map Prod.snd) := by
  let needs := cost.exact.map some ++ List.replicate cost.generic none
  change (choose? needs (pool.map floating ++ sources)).isSome ↔ _
  rw [choose_iff_assignment]
  induction sources generalizing pool with
  | nil =>
    simpa [needs,floating,← choose_iff_assignment] using choose_from_pool_iff cost pool
  | cons src rest ih =>
    have rearrange := @List.perm_middle Supply src (pool.map floating) rest
    change Feasible needs (pool.map floating ++ src :: rest) ↔ CanFund cost pool (src.2 :: rest.map Prod.snd)
    constructor
    · intro paid
      rcases (commit_source _ _ _).mp (paid.reorder rearrange) with skipped | ⟨m,allowed,used⟩
      · exact .skip ((ih pool).mp skipped)
      · exact .tap m allowed ((ih (m :: pool)).mp used)
    · intro funded
      apply Feasible.reorder (order := rearrange.symm)
      apply (commit_source _ _ _).mpr
      cases funded with
      | skip h => exact .inl ((ih _).mpr h)
      | tap m allowed h => exact .inr ⟨m,allowed,(ih (m :: pool)).mpr h⟩

end Qedh.Payment

namespace Qedh.Play

/-- At the board used for payment, the planner and affordability test use the same
effective price and the same eligible sources. Subsequent actions recheck tap legality. -/
theorem preparePayment_iff_canFund [DecidableEq α] (book : Rulebook α) (s : State α)
    (p : Player) (cost : Cost) :
    (preparePayment? book s p cost).isSome ↔
      (Situation.mk {s with window := .manaPayment p} s.board p).CanPayMana book cost := by
  simp only [preparePayment?, Situation.CanPayMana]
  split
  · rfl
  · rename_i noTriggers
    simp [Situation.planMana?, noTriggers, Payment.choose_iff_canFund, fundingSources, List.map_map, Function.comp_def]


end Qedh.Play
