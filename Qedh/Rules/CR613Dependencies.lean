import Qedh.Types

namespace Qedh.LayerOrder

/-- CR 613.8. Each row names the other, currently unapplied effects for which
this effect must wait. Indices distinguish even two identical declarations. -/
def graph (waits : ε → ε → Bool) (pending : List ε) : List (List Nat) :=
  let indexed := pending.zipIdx
  indexed.map fun (e,i) => indexed.filterMap fun (other,j) =>
    if i != j && waits e other then some j else none

private def reachable (edges : List (List Nat)) (goal : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | n+1, seen, frontier =>
    if frontier.contains goal then true else
      let seen := frontier ++ seen
      let next := ((frontier.flatMap fun i => edges[i]?.getD []).filter (!seen.contains ·)).eraseDups
      !next.isEmpty && reachable edges goal n seen next

/-- CR 613.8b. An edge within a cycle cannot make its source wait. Edges
leaving that cycle, including a third effect's dependence on it, still count.
Input order supplies timestamp order among the eligible effects. -/
def nextIndex (edges : List (List Nat)) : Nat :=
  let indexed := edges.zipIdx
  let reaches := fun i j => reachable edges j edges.length [] [i]
  (indexed.find? fun (deps,i) =>
    deps.isEmpty || (deps.all (fun j => reaches j i) &&
      indexed.all (fun (_,j) => !reaches i j || reaches j i))).map Prod.snd |>.getD 0

/-- Select one occurrence, preserving the relative order of the remainder. -/
def takeAt (first : ε) : List ε → Nat → ε × List ε
  | [], _ => (first,[])
  | tail, 0 => (first,tail)
  | x :: xs, i+1 =>
    let (e,rest) := takeAt x xs i
    (e,first :: rest)

theorem takeAt_perm (first : ε) (tail : List ε) (i : Nat) :
    ((takeAt first tail i).1 :: (takeAt first tail i).2).Perm (first :: tail) := by
  induction tail generalizing first i with
  | nil => simp [takeAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [takeAt]
    | succ i => exact (List.Perm.swap _ _ _).trans ((ih x i).cons first)

def takeNext (sameGroup : ε → ε → Bool) (waits : σ → ε → ε → Bool)
    (state : σ) (first : ε) (tail : List ε) : ε × List ε :=
  let peers := tail.takeWhile (sameGroup first)
  if peers.isEmpty then (first,tail)
  else takeAt first tail (nextIndex (graph (waits state) (first :: peers)))

theorem takeNext_perm {first : ε} {tail : List ε} :
    ((takeNext group waits state first tail).1 :: (takeNext group waits state first tail).2).Perm (first :: tail) := by
  simp only [takeNext]
  split
  · exact List.Perm.refl _
  · exact takeAt_perm ..

private def steps (group : ε → ε → Bool) (waits : σ → ε → ε → Bool) (apply : σ → ε → σ) :
    Nat → σ → List ε → σ
  | 0, state, _ => state
  | _+1, state, [] => state
  | _+1, state, [e] => apply state e
  | n+1, state, first :: x :: xs =>
    let chosen := takeNext group waits state first (x :: xs)
    steps group waits apply n (apply state chosen.1) chosen.2

/-- CR 613.8c. Rebuild the dependencies on the new state at each step.
The initial list is in layer, sublayer, CDA and timestamp order. -/
def run (group : ε → ε → Bool) (waits : σ → ε → ε → Bool) (apply : σ → ε → σ)
    (s : σ) (es : List ε) : σ := steps group waits apply es.length s es

theorem run_preserves (group : ε → ε → Bool) (waits : σ → ε → ε → Bool) (apply : σ → ε → σ)
    (observe : σ → β) (stable : ∀ s e, observe (apply s e) = observe s) (s : σ) (es : List ε) :
    observe (run group waits apply s es) = observe s := by
  unfold run
  generalize es.length = n
  induction n generalizing s es with
  | zero => rfl
  | succ n ih =>
    match es with
    | [] => rfl
    | [e] => exact stable s e
    | e :: f :: fs => exact (ih ..).trans (stable ..)

theorem remaining_length (group : ε → ε → Bool) (waits : σ → ε → ε → Bool)
    (s : σ) (e : ε) (es : List ε) :
    (takeNext group waits s e es).2.length = es.length :=
  Nat.succ.inj (takeNext_perm (group := group) (waits := waits) (state := s)).length_eq

/-- Every input occurrence is applied exactly once, even in a dependency loop.
Clients can reason about the chosen ordering independently of the evaluator. -/
theorem run_is_permutation (group : ε → ε → Bool) (waits : σ → ε → ε → Bool) (apply : σ → ε → σ)
    (s : σ) (es : List ε) :
    ∃ order : List ε, order.Perm es ∧ run group waits apply s es = order.foldl apply s := by
  unfold run
  generalize h : es.length = n
  induction n generalizing s es with
  | zero =>
    have empty := List.length_eq_zero_iff.mp h
    subst es
    exact ⟨[], .nil, rfl⟩
  | succ n ih =>
    match es with
    | [] => simp at h
    | [e] => exact ⟨[e], .refl _, rfl⟩
    | e :: f :: fs =>
      let chosen := takeNext group waits s e (f :: fs)
      have restLength : chosen.2.length = n :=
        (remaining_length group waits s e (f :: fs)).trans (Nat.succ.inj h)
      obtain ⟨order,permuted,done⟩ := ih (apply s chosen.1) chosen.2 restLength
      exact ⟨chosen.1 :: order, (permuted.cons _).trans takeNext_perm, done⟩

end Qedh.LayerOrder
