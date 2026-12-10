import Qedh.Rules.CR613Layers

namespace Qedh.LayerOrder

/-- Within the first layer/sublayer and CDA group, choose the earliest
eligible occurrence. Removing that occurrence preserves the timestamps of
all others, including equal effects at different positions. -/
def AppliesNext (group : ε → ε → Bool) (depends : σ → ε → ε → Bool)
    (s : σ) (first : ε) (tail : List ε) (chosen : ε) (remaining : List ε) : Prop :=
  let deps := graph (depends s) (first :: tail.takeWhile (group first))
  ∃ i : Occurrence deps, NextEffect deps i ∧
    (first :: tail)[i.val]? = some chosen ∧ remaining = (first :: tail).eraseIdx i.val

/-- CR 613.8b–c. Each effect is eligible on the position left by its
predecessor. Dependency and timestamp order are reconsidered at every step. -/
inductive AppliesInOrder (group : ε → ε → Bool) (depends : σ → ε → ε → Bool) (apply : σ → ε → σ) :
    σ → List ε → σ → Prop
  | done : AppliesInOrder group depends apply s [] s
  | step : AppliesNext group depends s first tail chosen remaining →
      AppliesInOrder group depends apply (apply s chosen) remaining result →
      AppliesInOrder group depends apply s (first :: tail) result

/-- CR 613.8b. The dependency and timestamp rules determine one occurrence,
including when some effects are indistinguishable or participate in a loop. -/
theorem unique_next_effect (deps : List (List Nat)) (nonempty : 0 < deps.length) :
    ∃ chosen : Occurrence deps, NextEffect deps chosen ∧
      ∀ other, NextEffect deps other → other = chosen := by
  let chosen : Occurrence deps := ⟨nextIndex deps, nextIndex_in_range nonempty⟩
  have next : NextEffect deps chosen := (nextIndex_iff deps chosen).mp rfl
  exact ⟨chosen, next, fun other eligible =>
    Fin.ext (Nat.le_antisymm (eligible.2 chosen next.1) (next.2 other eligible.1))⟩

/-- An edge goes from the waiting occurrence to its prerequisite. -/
theorem graph_edge_iff (waits : ε → ε → Bool) (peers : List ε) (i j : Fin peers.length) :
    j.val ∈ (graph waits peers)[i.val]'(by simp [graph]) ↔
      i ≠ j ∧ waits peers[i.val] peers[j.val] = true := by
  simp only [graph, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.mem_filterMap,
    Prod.exists, List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨other,k,mem,h⟩
    split at h
    · rename_i yes
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans mem)
      simpa [Fin.ext_iff] using yes
    · contradiction
  · rintro ⟨ne,edge⟩
    refine ⟨peers[j.val],j.val, by simp, ?_⟩
    simp [Fin.val_ne_of_ne ne, edge]

private theorem takeAt_spec (first : ε) (es : List ε) (i : Nat) (h : i < es.length + 1) :
    (first :: es)[i]? = some (takeAt first es i).1 ∧
    (takeAt first es i).2 = (first :: es).eraseIdx i := by
  induction es generalizing first i with
  | nil =>
    have : i = 0 := by simpa using h
    subst i
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      obtain ⟨a,b⟩ := ih x i (by simpa using h)
      simp [takeAt,a,b]

theorem takeNext_iff :
    takeNext group depends s first tail = (chosen, remaining) ↔
      AppliesNext group depends s first tail chosen remaining := by
  let deps := graph (depends s) (first :: tail.takeWhile (group first))
  have size : deps.length = (tail.takeWhile (group first)).length + 1 := by simp [deps,graph]
  have live : 0 < deps.length := by omega
  let i : Occurrence deps := ⟨nextIndex deps, nextIndex_in_range live⟩
  have bound : i.val < tail.length + 1 := by
    have := i.isLt
    have := (List.takeWhile_sublist (l := tail) (group first)).length_le
    omega
  change takeAt first tail i.val = _ ↔ _
  obtain ⟨element,rest⟩ := takeAt_spec first tail i.val bound
  constructor
  · intro h
    exact ⟨i,(nextIndex_iff deps i).mp rfl, by simpa [h] using element, by simpa [h] using rest⟩
  · rintro ⟨j,next,elem,others⟩
    have eq : i = j := Fin.ext ((nextIndex_iff deps j).mpr next)
    subst j
    exact Prod.ext (Option.some.inj (element.symm.trans elem)) (rest.trans others.symm)

private theorem run_appliesInOrder (group : ε → ε → Bool) (depends : σ → ε → ε → Bool)
    (apply : σ → ε → σ) (s : σ) (effects : List ε) :
    AppliesInOrder group depends apply s effects (run group depends apply s effects) := by
  generalize lengthEq : effects.length = n
  induction n generalizing effects s with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp lengthEq
    exact .done
  | succ n ih =>
    cases effects with
    | nil => contradiction
    | cons first tail =>
      rw [run_cons]
      apply AppliesInOrder.step (takeNext_iff.mp rfl)
      exact ih _ _ ((remaining_length group depends s first tail).trans (Nat.succ.inj lengthEq))

/-- CR 613.8. Running a timestamp-ordered list yields precisely the result
of applying one eligible effect at a time to the changing game position. -/
theorem run_iff_appliesInOrder (group : ε → ε → Bool) (depends : σ → ε → ε → Bool)
    (apply : σ → ε → σ) (s : σ) (effects : List ε) (result : σ) :
    run group depends apply s effects = result ↔ AppliesInOrder group depends apply s effects result := by
  constructor
  · rintro rfl
    exact run_appliesInOrder ..
  · intro execution
    induction execution with
    | done => rfl
    | step next _ ih => rw [run_cons, takeNext_iff.mpr next]; exact ih

instance [DecidableEq ε] (group : ε → ε → Bool) (depends : σ → ε → ε → Bool)
    (s : σ) (first : ε) (tail : List ε) (chosen : ε) (remaining : List ε) :
    Decidable (AppliesNext group depends s first tail chosen remaining) :=
  decidable_of_iff _ takeNext_iff

instance [DecidableEq σ] (group : ε → ε → Bool) (depends : σ → ε → ε → Bool)
    (apply : σ → ε → σ) (s : σ) (effects : List ε) (result : σ) :
    Decidable (AppliesInOrder group depends apply s effects result) :=
  decidable_of_iff _ (run_iff_appliesInOrder ..)

end Qedh.LayerOrder

namespace Qedh

/-- CR 613.8a, for the effects represented by LayerWork. Applying the
prerequisite must change the work of the waiting effect on this board. -/
theorem Effect.dependsOn_iff (board : Board α) (waiting prerequisite : Effect α) :
    waiting.dependsOn board prerequisite = true ↔
      waiting.layer = prerequisite.layer ∧
      waiting.characteristicDefining = prerequisite.characteristicDefining ∧
      waiting.work board ≠ waiting.work (prerequisite.apply board) := by
  simp [Effect.dependsOn, and_assoc]

/-- The power/toughness scheduler uses the dependency predicate on the
current board for each remaining stat setting. -/
theorem StatSetting.run_iff (board : Board α) (settings : List (StatSetting α)) (result : Board α) :
    StatSetting.run board settings = result ↔
      LayerOrder.AppliesInOrder (fun a b => a.layer == b.layer)
        StatSetting.dependsOn StatSetting.apply board settings result :=
  LayerOrder.run_iff_appliesInOrder ..

end Qedh
