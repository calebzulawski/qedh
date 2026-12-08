import Qedh.Rules.CR400ZoneProofs
import Qedh.Rules.CR608Resolution

namespace Qedh

theorem OpenSearch.distinct_candidates (s : State α) (search : OpenSearch) :
    (search.options s.board).candidates.Nodup := by
  have zone := s.board.zone_refs_distinct search.plan.zone s.board_refs_distinct
  apply List.pairwise_map.mpr
  exact (((List.pairwise_map.mp zone).filter _).filter _).filter _

private theorem SearchPlan.bounded (plan : SearchPlan) (n : Nat) :
    (plan.bounds n).1 ≤ (plan.bounds n).2 ∧ (plan.bounds n).2 ≤ n := by
  cases h : plan.quantity <;> simp [bounds, h, Nat.min_le_right] <;>
    split <;> simp

/-- Every live search has a legal answer. The prefix of the candidates of
minimum required length witnesses existence even for short or empty zones. -/
theorem OpenSearch.has_legal_find (s : State α) (search : OpenSearch) :
    ∃ found, (search.options s.board).Legal found := by
  let opts := search.options s.board
  have distinct := search.distinct_candidates s
  have bounds : opts.minimum ≤ opts.maximum ∧ opts.maximum ≤ opts.candidates.length := by
    simpa [opts,options] using search.plan.bounded (search.options s.board).candidates.length
  have enough := Nat.le_trans bounds.1 bounds.2
  let found := opts.candidates.take opts.minimum
  have length : found.length = opts.minimum := by simp [found,Nat.min_eq_left enough]
  refine ⟨found,(List.take_sublist _ _).nodup distinct,?_,?_,?_⟩
  · exact (List.take_sublist _ _).subset
  · rw [length]
    exact Nat.le_refl _
  · rw [length]
    exact bounds.1

/-- The legality theorem above also supplies an accepted move through the
resolution API whenever the searcher has an open search decision. -/
theorem State.search_can_finish [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (shown : s.searchOptionsFor? p = some opts) : ∃ found, (findCards? book s p found).isSome = true := by
  have info := shown
  unfold searchOptionsFor? at info
  cases h : s.currentSearch? p with
  | none => simp [h] at info
  | some t =>
    obtain ⟨prompt,search,body⟩ := t
    simp [h] at info
    subst opts
    obtain ⟨found,valid⟩ := search.has_legal_find s
    exact ⟨found,(findCards_iff book s p _ shown found).mpr valid⟩

theorem CombinedSearch.empty_groups_legal (opts : List SearchOptions)
    (zero : ∀ o ∈ opts, o.minimum = 0) :
    Legal opts (opts.map fun _ => []) := by
  have flat : (opts.map (fun _ => ([] : List Ref))).flatten = [] := by
    induction opts <;> simp_all
  have zipped : opts.zip (opts.map (fun _ => ([] : List Ref))) = opts.map (fun o => (o,[])) :=
    List.map_prod_left_eq_zip.symm
  refine ⟨by simp,by simp [flat],?_⟩
  rw [zipped]
  intro pair mem
  obtain ⟨o,inside,rfl⟩ := List.mem_map.mp mem
  simp [flat,SearchOptions.reserve,SearchOptions.Legal,zero o inside]

theorem CombinedSearch.omit_qualified (search : CombinedSearch) (b : Board α)
    (qualified : ∀ r ∈ search.requests, r.quality ≠ .anyCard) :
    Legal (search.options b) (search.requests.map fun _ => []) := by
  have groups : search.requests.map (fun _ => ([] : List Ref)) =
      (search.options b).map (fun _ => []) := by simp [options,List.map_map,Function.comp_def]
  rw [groups]
  apply empty_groups_legal
  intro opt mem
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  simp [OpenSearch.options,SearchPlan.bounds,Zone.isPublic,qualified r inside]

/-- Any number of qualified library requests can all fail to find, even if
every requested card exists. This gives an accepted move in the public API. -/
theorem State.combined_search_can_omit_all [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (shown : s.combinedSearchFor? p = some (prompt,search))
    (qualified : ∀ r ∈ search.requests, r.quality ≠ .anyCard) :
    (findCardGroups? book s p (search.requests.map fun _ => [])).isSome = true :=
  (findCardGroups_iff book s p shown _).mpr (search.omit_qualified s.board qualified)

end Qedh
