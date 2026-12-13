import Qedh.Rules.CR400Zones

namespace Qedh

/-- CR 114.2–3. An unnamed emblem uses the empty name field. The definition
key used to look up its abilities never becomes an in-game name. -/
def EmblemDefinition.object (d : EmblemDefinition α) (recipient : Player) : Card α :=
  { printed := { name := d.name.getD "", types := [], abilities := d.first :: d.additional }
    kind := .emblem, place := .command, owner := recipient }

/-- CR 408.2. Each recipient gets a distinct emblem directly in the command zone. -/
def State.giveEmblem (s : State α) (p : Player) (definition : EmblemDefinition α) : State α :=
  let raised := s.makeRoomAtTop .command
  {raised with cards := raised.cards ++ [definition.object p]}

end Qedh
