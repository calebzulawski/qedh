import QedhTests.XMage

namespace Qedh.Tests.Divisions
open Cards

theorem surviving_share (ctx : TargetContext α) (id : StackId) (range : TargetRange)
    (domain : DivisionDomain) (ts : List Target) (shares : TargetDivision) (t : Target) (n : Nat) :
    (match (TargetSlot.divided range domain).recheck ctx id ts shares with
      | .division members => (t,n) ∈ members | _ => False) ↔
    (t,n) ∈ ts.zip shares ∧ (TargetSlot.divided range domain).memberSlot.accepts ctx id t = true := by
  simp [TargetSlot.recheck]

theorem casting_checks_division [DecidableEq α] (v : Situation α) (book : Rulebook α) (spell : Object α)
    (ts : List Target) (counts : List Nat) (h : spellTargetCounts? v book spell ts = some counts) :
    ∃ text, spell.selectedSpell? book = some text ∧ ∃ requirements,
      divisionRequirements? v.game (.spell spell) text.bodies counts = some requirements ∧
      ValidDivisions requirements spell.card.divisions := by
  unfold spellTargetCounts? at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨text, found, widths, _, accepted⟩ := h
  refine ⟨text, found, ?_⟩
  simp [guard] at accepted
  obtain ⟨ok, rfl⟩ := accepted
  exact (divisionsFit_iff ..).mp ok

private theorem positive_length_le_sum (shares : TargetDivision) (pos : ∀ n ∈ shares, 0 < n) :
    shares.length ≤ shares.sum := by
  induction shares with
  | nil => simp
  | cons n ns ih =>
    have hn := pos n (by simp)
    have tail := ih (fun m mem => pos m (by simp [mem]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The budget bound used for required trigger targets is necessary and
sufficient for an announcement of that size. -/
theorem division_exists_iff (count total : Nat) :
    (∃ shares : TargetDivision, shares.Valid count total) ↔ count ≤ total := by
  constructor
  · rintro ⟨shares, h, pos, zero | sum⟩
    · omega
    · have := positive_length_le_sum shares pos
      omega
  · intro fits
    cases count with
    | zero => exact ⟨[], by simp [TargetDivision.Valid]⟩
    | succ k =>
      refine ⟨(total - k) :: List.replicate k 1, TargetDivision.witness_valid _ _ _ ?_⟩
      simp [TargetDivision.witness?, show k < total by omega]

theorem copying_ability_keeps_shares (s : State α) (ability : AbilityInstance α) (p : Player)
    (ts : List Target) :
    ((s.putAbilityCopy ability p ts).stackAbilities.head?).map (·.ability.divisions) = some ability.divisions := by
  simp only [State.putAbilityCopy, State.watchAbility, State.watchDurations]
  split <;> rfl

private def divided (amount : NumberExpr []) := AbilityBody.withDivision {} .anyDamageTarget amount fun group =>
  [.distribute .damage group]

private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text := {printed := face, place, owner}
private def initial (bodies : List AbilityBody) : State Text :=
  let face : Face Text := {
    name := "Division witness", types := [.instant], cost := some {},
    abilities := bodies.map (.text ∘ .spell)}
  {cards := [card face .hand, card grizzlyBears (.battlefield .two) .two]}
private def bear := Target.object ⟨1,0⟩
private def cast (s : State Text) (ts : List Target) (ds : List TargetDivision) (counts : List Nat := []) := do
  let move ← Play.prepareCast? book s .one ⟨0,0⟩ ts (choices := {divisions := ds, targetCounts := counts})
  play? book s move
private def finish (s : State Text) := replay book s [.act .one .pass, .act .two .pass]

theorem checked_announcements :
    let s := initial [divided (.constant 3)]
    let ok := fun ds => (cast s [bear,.player .two] ds).isSome
    [ok [[1,2]],ok [[2,1]],ok [[0,3]],ok [[1,1]],ok [[2,2]],ok [[3]],ok [],
      ok [[1,2],[]], (cast s [] [[]]).isSome, (cast (initial [{}]) [] [[1]]).isSome] =
    [true,true,false,false,false,false,false,false,true,false] := by decide +kernel

/-- Losing the first target discards its two damage. The third target on the
copy receives the share that was announced at that position on the original. -/
theorem original_and_copy : (do
    let s ← cast (initial [divided (.constant 4)]) [bear,.player .one,.player .two] [[2,1,1]]
    let copy ← copyStackObject? book s (.spell ⟨0,1⟩) .one (some [.player .two,.player .one,bear])
    let missing := copy.moveToTop ⟨1,0⟩ .exile
    let first ← finish missing
    let settled ← play? book first (.stateBased [])
    let second ← finish settled
    return (copy.stack.map StackObject.divisions, first.life, second.life)) =
    some ([[[2,1,1]],[[2,1,1]]],⟨19,18⟩,⟨18,17⟩) := by decide +kernel

theorem retargeted_division : (do
    let s ← cast (initial [divided (.constant 5)]) [bear,.player .two] [[4,1]]
    let changed ← changeStackTargets? book s (.spell ⟨0,1⟩) .one [.player .one,.player .two]
    let final ← finish changed
    return (changed.stack.map StackObject.divisions, final.life)) = some ([[[4,1]]],⟨16,19⟩) := by decide +kernel

/-- Losing life while the spell is on the stack does not reopen the division. -/
theorem frozen_computed_total : (do
    let s ← cast (initial [divided (.lifeTotal .controller)]) [.player .two] [[20]]
    let changed := {s with life := ⟨5,20⟩}
    let result ← finish changed
    return result.life) = some ⟨5,0⟩ := by decide +kernel

theorem separate_divisions : (do
    let s ← cast (initial [divided (.constant 2), divided (.constant 3)]) [.player .one,.player .one,.player .two]
      [[2],[1,2]] [1,2]
    guard ((cast (initial [divided (.constant 2), divided (.constant 3)]) [.player .one,.player .one,.player .two]
      [[3],[1,1]] [1,2]).isNone)
    let result ← finish s
    return result.life) = some ⟨17,18⟩ := by decide +kernel

private def loyal : State Text :=
  let f : Face Text := {
    name := "Variable loyalty witness", types := [.planeswalker], startingLoyalty := 4,
    abilities := [.text (.activated {loyalty := some .minusX} (divided .announcedX))]}
  {cards := [{card f (.battlefield .one) with counters := List.replicate 4 .loyalty}]}

theorem activation_uses_announced_x : (do
    let m ← Play.prepareActivation? book loyal .one ⟨0,0⟩ 0 [.player .two] {x := 3, divisions := [[3]]}
    let s ← play? book loyal m
    let result ← finish s
    return (s.stack.map StackObject.divisions, result.life)) = some ([[[3]]],⟨20,17⟩) := by decide +kernel

theorem triggered_division : (do
    let b := AbilityBody.withDivision (.exactly 2) .players (.constant 3) fun group =>
      [.distribute (.counters .poison) group]
    let s := initial [{}]
    let observer := {grizzlyBears with abilities := [.text (.triggered (.casts .controller .any) b)]}
    let waiting ← cast {s with cards := s.cards ++ [card observer (.battlefield .one)]} [] []
    let targets := [Target.player .one, .player .two]
    guard ((play? book waiting (.stackTriggers .one [{id := 0, targets, divisions := [[1,1]]}])).isNone)
    let stacked ← play? book waiting (.stackTriggers .one [{id := 0, targets, divisions := [[2,1]]}])
    let result ← finish stacked
    return ((result.playerCounters .one).count .poison, (result.playerCounters .two).count .poison)) = some (2,1) := by decide +kernel

theorem delayed_division_is_announced_when_triggered : (do
    let slot := TargetSlot.divided (.exactly 2) .players
    let body : AbilityBody := {instructions := [.delay (.begins .everyone (.step .endStep)) .once [slot]
      (.distribute .damage (.atIndex 0)) none [.constant 4]]}
    let announced ← cast (initial [body]) [] []
    let registered ← finish announced
    let fired := recordEvent book registered (.stepBegan .one .endStep)
    let [a] := fired.waiting | none
    let s ← play? book fired (.stackTriggers .one [{
      id := a.id, targets := [.player .one,.player .two], divisions := [[3,1]]}])
    let result ← finish s
    return result.life) = some ⟨17,19⟩ := by decide +kernel

theorem impossible_division_omits_trigger : (do
    let b := AbilityBody.withDivision (.exactly 2) .players (.constant 1) fun group => [.distribute .damage group]
    let observer := {grizzlyBears with abilities := [.text (.triggered (.casts .controller .any) b)]}
    let s := initial [{}]
    let waiting ← cast {s with cards := s.cards ++ [card observer (.battlefield .one)]} [] []
    let settled ← play? book waiting (.stackTriggers .one [.plain 0])
    return settled.stack.map StackObject.id) = some [.spell ⟨0,1⟩] := by decide +kernel

#guard (do
  let s ← cast (initial [divided (.constant 4)]) [bear,.player .two] [[1,3]]
  return (← (XMage.roundTripState s).toOption) == s) == some true

end Qedh.Tests.Divisions
