import Qedh.Rules.CR603Events
import Qedh.Rules.CR102Players

namespace Qedh

/-- CR 701.34a. Offer both players and all live permanents that currently
have counters. Control and targeting restrictions play no part. -/
def State.proliferationOptions (s : State α) : List CounterHolder :=
  let board := s.board
  let players := (duelSeating.apnap s.active).map CounterHolder.player
  let permanents := (board.inZone .battlefield).map fun object => CounterHolder.object object.ref
  (players ++ permanents).filter (s.holderEligible board true)

/-- CR 701.34a. Read each selected holder's counter kinds before applying
the batch. Multiple counters of a kind give one request for that kind. -/
def proliferationRequests (s : State α) (player : Player) (selected : List CounterHolder) : List CounterRequest :=
  selected.flatMap fun holder =>
    let kinds := (s.countersAt? holder).getD []
    kinds.eraseDups.map fun kind => ⟨holder,kind,1,some player,true⟩

theorem proliferationRequests_member (s : State α) (player : Player) (selected : List CounterHolder)
    (request : CounterRequest) : request ∈ proliferationRequests s player selected ↔
      request.holder ∈ selected ∧ request.kind ∈ (s.countersAt? request.holder).getD [] ∧
      request.delta = 1 ∧ request.actor = some player ∧ request.byEffect = true := by
  constructor
  · intro occurs
    obtain ⟨holder, member, generated⟩ := List.mem_flatMap.mp occurs
    obtain ⟨kind, present, rfl⟩ := List.mem_map.mp generated
    exact ⟨member,(mem_eraseDups _ _).mp present,rfl,rfl,rfl⟩
  · cases request with
    | mk holder kind delta actor byEffect =>
      rintro ⟨member,present,rfl,rfl,rfl⟩
      exact List.mem_flatMap.mpr ⟨holder,member,List.mem_map.mpr ⟨kind,(mem_eraseDups _ _).mpr present,rfl⟩⟩

/-- CR 701.34a. Existing replacement and prevention rules handle the entire
batch. The completed action remains observable when the choice is empty. -/
def finishProliferate [DecidableEq α] (book : Rulebook α) (s : State α) (player : Player)
    (chosen : List CounterHolder) : State α :=
  let board := s.board
  let selected := chosen.eraseDups.filter (s.holderEligible board true)
  let next := changeCounterBatch book board s (proliferationRequests s player selected)
  recordEvent book next (.proliferated ⟨player,selected⟩)

def beginProliferate [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (player : Player) : State α :=
  let options := s.proliferationOptions
  if options.isEmpty then finishProliferate book s player [] else
    let after : HolderBody := ⟨[], .finishProliferate player .boundHolders, ⟨[],rfl⟩, none⟩
    {s with resolutionPrompt := some ⟨player,.instructionChoice (.holders {options,requiresCounters := true} after),origin,[]⟩}

end Qedh
