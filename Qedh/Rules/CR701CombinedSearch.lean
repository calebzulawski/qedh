import Qedh.Rules.CR701Search

namespace Qedh

/-- The searcher sees one portion of one library. Each printed request has
its own quality, quantity, and candidate set within that portion. -/
def CombinedSearch.options (search : CombinedSearch) (b : Board α) : List SearchOptions :=
  search.requests.map fun find =>
    let openSearch : OpenSearch := ⟨⟨.library search.owner,find.quality,find.quantity⟩,search.portion⟩
    openSearch.options b

/-- After allocating other groups, an unqualified quantity still requires as
many of the remaining cards as possible. A qualified hidden-zone request may
find none. This treats overlapping qualities independently of printed order. -/
def SearchOptions.reserve (options : SearchOptions) (other : List Ref) : SearchOptions :=
  let available := options.candidates.filter (!other.contains ·)
  {options with
    candidates := available
    minimum := min options.minimum available.length
    maximum := min options.maximum available.length}

/-- An allocation is a list in printed request order. Every physical card
can satisfy at most one request. For each request, remove precisely the
cards allocated elsewhere before checking its ordinary search rule. -/
def CombinedSearch.Legal (options : List SearchOptions) (groups : List (List Ref)) : Prop :=
  groups.length = options.length ∧ groups.flatten.Nodup ∧
    ∀ pair ∈ options.zip groups,
      (pair.1.reserve (groups.flatten.filter (!pair.2.contains ·))).Legal pair.2

instance CombinedSearch.decidableLegal (options : List SearchOptions) (groups : List (List Ref)) :
    Decidable (CombinedSearch.Legal options groups) := by
  unfold CombinedSearch.Legal
  infer_instance

theorem CombinedSearch.distinct_found {options groups} (h : CombinedSearch.Legal options groups) :
    groups.flatten.Nodup := h.2.1

theorem CombinedSearch.one_group_per_request {opts groups} (h : CombinedSearch.Legal opts groups) :
    groups.length = opts.length := h.1

theorem CombinedSearch.request_legal {options groups} (valid : CombinedSearch.Legal options groups)
    (member : (opt,found) ∈ options.zip groups) :
    (opt.reserve (groups.flatten.filter (!found.contains ·))).Legal found := valid.2.2 _ member

theorem SearchOptions.reserve_perm (opt : SearchOptions) (h : xs.Perm ys) :
    opt.reserve xs = opt.reserve ys := by
  have same : (fun r : Ref => !xs.contains r) = (fun r => !ys.contains r) := by
    funext r
    rw [h.contains_eq]
  simp only [reserve,same]

/-- Reordering requests together with their proposed answers preserves
legality, including overlapping descriptions and shortages. The order of
their subsequent reveal and movement instructions is separately preserved. -/
theorem CombinedSearch.perm_iff {a b : List (SearchOptions × List Ref)} (h : a.Perm b) :
    Legal (a.map Prod.fst) (a.map Prod.snd) ↔ Legal (b.map Prod.fst) (b.map Prod.snd) := by
  have refs := (h.map Prod.snd).flatten
  have zipped (xs : List (SearchOptions × List Ref)) :
      (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
    rw [List.zip_map']
    exact List.map_id xs
  simp only [Legal,List.length_map,zipped,true_and]
  constructor
  · rintro ⟨unique,each⟩
    refine ⟨refs.nodup unique,?_⟩
    intro pair mem
    rw [← pair.1.reserve_perm (refs.filter (!pair.2.contains ·))]
    exact each pair (h.mem_iff.mpr mem)
  · rintro ⟨unique,each⟩
    refine ⟨refs.symm.nodup unique,?_⟩
    intro pair mem
    rw [pair.1.reserve_perm (refs.filter (!pair.2.contains ·))]
    exact each pair (h.mem_iff.mp mem)

def CombinedSearch.bind (search : CombinedSearch) (groups : List (List Ref)) : List BoundInstruction :=
  (search.requests.zip groups).flatMap fun (r,found) => r.use.bind found :: r.following

def State.combinedSearchFor? (s : State α) (p : Player) : Option (ResolutionPrompt α × CombinedSearch) := do
  let prompt ← s.effectiveSearchPrompt?
  let .findCardGroups search := prompt.question | none
  guard (s.outcome.isNone && prompt.owner == p && s.window == .searching p search.owner)
  return (prompt,search)

end Qedh
