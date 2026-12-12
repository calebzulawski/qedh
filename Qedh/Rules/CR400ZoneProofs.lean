import Qedh.Rules.CR400Zones

namespace Qedh

/-- Every object came from a different physical slot, including when a
referee loads an arbitrary list of cards with arbitrary generations. -/
theorem State.base_refs_distinct (s : State α) : (s.baseBoard.map Object.ref).Nodup := by
  have slots : (s.cards.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  apply List.pairwise_map.mpr
  apply List.pairwise_filterMap.mpr
  apply (List.pairwise_map.mp slots).imp
  intro (c,i) (d,j) diff a ha b hb eq
  dsimp at ha hb
  split at ha <;> simp_all only [reduceCtorEq, Option.some.injEq]
  split at hb <;> simp_all only [reduceCtorEq, Option.some.injEq]
  subst a
  subst b
  exact diff (congrArg Ref.slot eq)

theorem State.board_refs_distinct (s : State α) : (s.board.map Object.ref).Nodup := by
  rw [s.board_refs]
  exact s.base_refs_distinct

theorem Board.zone_refs_distinct (b : Board α) (zone : Zone) (distinct : (b.map Object.ref).Nodup) :
    ((b.inZone zone).map Object.ref).Nodup := by
  apply List.pairwise_map.mpr
  apply ((orderedBy_perm _ _).symm.pairwise_iff (fun h => Ne.symm h)).mp
  exact (List.pairwise_map.mp distinct).filter _

theorem State.zone_refs_distinct (s : State α) (zone : Zone) :
    ((s.baseBoard.inZone zone).map Object.ref).Nodup :=
  Board.zone_refs_distinct _ _ s.base_refs_distinct

/-- CR 400.7. A permitted move identifies the live incarnation in its original slot. -/
theorem State.moveDestination_source (s : State α) (r : Ref) (to : Place) (b : Option (Board α))
    (allowed : s.moveDestination? r to b = some (c, dest)) :
    s.cards[r.slot]? = some c ∧ c.ceased = false ∧ c.generation = r.generation := by
  cases found : s.cards[r.slot]? with
  | none => simp [State.moveDestination?, found] at allowed
  | some card =>
    by_cases valid : card.ceased = false ∧ card.generation = r.generation
    · unfold State.moveDestination? at allowed
      rw [found] at allowed
      dsimp only at allowed
      repeat' split at allowed
      all_goals simp_all
    · by_cases ended : card.ceased
      · simp [State.moveDestination?,found,ended] at allowed
      · have stale : card.generation ≠ r.generation := fun eq => valid ⟨by simpa using ended, eq⟩
        simp [State.moveDestination?,found,stale] at allowed

private theorem edit_arrival (st : State α) (r : Ref) (c : Card α) (dest : Place)
    (method : Option CastingChoice) (atSlot : st.cards[r.slot]? = some c)
    (live : c.ceased = false) (generation : c.generation = r.generation) (a b : Nat) :
    let moved := (st.makeRoomAtTop (dest.zone c.owner)).edit r (fun x =>
      x.enter dest (castingChoice := method) (firstStickerTime := a) (objectTimestamp := b))
    moved.cards[r.slot]?.map (fun x => (x.owner,x.generation,x.place,x.position)) =
      some (c.owner,r.next.generation,dest,0) := by
  have fields (x : Card α) :
      (x.enter dest 0 method a b).owner = x.owner ∧ (x.enter dest 0 method a b).generation = x.generation + 1 ∧
      (x.enter dest 0 method a b).place = dest ∧ (x.enter dest 0 method a b).position = 0 := ⟨rfl,rfl,rfl,rfl⟩
  simp [State.edit, State.makeRoomAtTop, atSlot, live, generation, Ref.next]
  split <;> simp [live, generation, (fields _).1, (fields _).2.1, (fields _).2.2.1, (fields _).2.2.2]

/-- CR 400.7–8, 403.4, 404.1, 405.2. When a zone change is accepted, the
actual destination receives a fresh object in the same physical slot at
position zero. A replacement can give it a different destination. -/
theorem State.moveToTop_arrival (s : State α) (r : Ref) (c : Card α) (requested dest : Place)
    (before : Option (Board α)) (method : Option CastingChoice)
    (allowed : s.moveDestination? r requested before = some (c,dest))
    (newObject : c.place.zone c.owner ≠ dest.zone c.owner ∨
      dest.zone c.owner = .exile ∨ dest.zone c.owner = .command) :
    ((s.moveToTop r requested method before).cards[r.slot]?).map (fun x => (x.owner,x.generation,x.place,x.position)) =
      some (c.owner,r.next.generation,dest,0) := by
  obtain ⟨atSlot,live,generation⟩ := s.moveDestination_source r requested before allowed
  have relocate : (c.place.zone c.owner == dest.zone c.owner && dest.zone c.owner != .exile &&
      dest.zone c.owner != .command) = false := by
    rcases newObject with h | h | h <;> simp [h]
  unfold State.moveToTop
  simp only [allowed, relocate, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind]
  have unchanged (x : Card α) :
      (let y := if x.phasedOut.isNone && x.attachedTo == some r then {x with attachment := none} else x
       (y.owner,y.generation,y.place,y.position)) = (x.owner,x.generation,x.place,x.position) := by split <;> rfl
  split
  · simp only [List.getElem?_map, Option.map_map, Function.comp_def, unchanged]
    apply edit_arrival _ r c dest method _ live generation
    repeat' first | exact atSlot | split
  · apply edit_arrival _ r c dest method _ live generation
    repeat' first | exact atSlot | split

/-- CR 614.6. Two proposed moves with the same destination after replacements
produce the same state, including the new incarnation and last known information. -/
theorem State.same_move_after_replacement (s : State α) (r : Ref) (a b : Place)
    (before : Option (Board α)) (method : Option CastingChoice)
    (same : s.destinationAfterReplacements r a before = s.destinationAfterReplacements r b before) :
    s.moveToTop r a method before = s.moveToTop r b method before := by
  have allowed : s.moveDestination? r a before = s.moveDestination? r b before := by
    simp only [State.moveDestination?, same]
  unfold State.moveToTop
  rw [allowed]

/-- CR 400.8, 406.2/7, 701.13a. Every accepted exile from any zone puts
the same physical card in exile with its owner and a fresh object identity. -/
theorem State.exile_incarnation (s : State α) (r : Ref) (c : Card α) (b : Option (Board α))
    (allowed : s.moveDestination? r .exile b = some (c,.exile)) :
    ((s.moveToTop r .exile (before := b)).cards[r.slot]?).map (fun x => (x.owner,x.generation,x.place)) =
      some (c.owner,r.next.generation,Place.exile) := by
  have placed := s.moveToTop_arrival r c .exile .exile b none allowed (Or.inr (Or.inl rfl))
  have result := congrArg (Option.map (fun (owner, gen, place, _) => (owner, gen, place))) placed
  simpa [Option.map_map, Function.comp_def] using result

/-- An ordinary live card outside the command zone needs no extra premise
about move acceptance. CR 400.4b restricts certain command-zone card types. -/
theorem State.exile_card (s : State α) (r : Ref) (c : Card α)
    (atSlot : s.cards[r.slot]? = some c) (live : c.ceased = false) (generation : c.generation = r.generation)
    (present : c.phasedOut = none) (kind : c.kind = .card) (fromZone : c.place.zone c.owner ≠ .command) :
    ((s.moveToTop r .exile).cards[r.slot]?).map (fun x => (x.owner,x.generation,x.place)) =
      some (c.owner,r.next.generation,Place.exile) := by
  apply s.exile_incarnation r c none
  simp [State.moveDestination?, atSlot, live, generation, present, Card.isToken, kind, State.destinationAfterReplacements, fromZone,
    show Place.zone c.owner .exile = .exile from rfl]

/-- An ordinary card already in exile can be exiled again. The destination
rule admits this move and the object in that slot acquires its next generation. -/
theorem State.reexile_card (s : State α) (r : Ref) (c : Card α)
    (atSlot : s.cards[r.slot]? = some c) (live : c.ceased = false) (generation : c.generation = r.generation)
    (present : c.phasedOut = none) (kind : c.kind = .card) (exiled : c.place = .exile) :
    ((s.moveToTop r .exile).cards[r.slot]?).map (fun x => (x.owner,x.generation,x.place)) =
      some (c.owner,r.next.generation,Place.exile) := by
  exact s.exile_card r c atSlot live generation present kind (by simp [exiled, Place.zone])

end Qedh
