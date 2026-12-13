import Qedh.Model

namespace Qedh

/-- CR 700.6. Historic includes any object with one of these characteristics.
The caller supplies any zone or object-kind restriction. -/
def ObjectFilter.historic : ObjectFilter :=
  .either (.hasSupertype .legendary) (.either (.hasType .artifact) (.subtype (.classified .enchantment "Saga")))

/-- CR 700.9. Equipment can have either controller. An Aura counts when
it is controlled by the same player as the permanent it enchants. -/
def ObjectFilter.modified : ObjectFilter :=
  .both (.inZone .battlefield) (.either .hasCounters
    (.either (.hasAttached (.subtype (.classified .artifact "Equipment")))
      (.hasAttached (.subtype (.classified .enchantment "Aura")) true)))

/-- CR 700.12–12a. Use with a permanent selector for controlled outlaws,
or with a card selector when the instruction specifies a different zone. -/
def ObjectFilter.outlaw : ObjectFilter :=
  .either (.subtype (.classified .creature "Assassin"))
    (.either (.subtype (.classified .creature "Mercenary"))
      (.either (.subtype (.classified .creature "Pirate"))
        (.either (.subtype (.classified .creature "Rogue")) (.subtype (.classified .creature "Warlock")))))

/-- CR 700.16. A worthy object is a legendary creature that is red or white
and lacks the Villain creature type. -/
def ObjectFilter.worthy : ObjectFilter :=
  .both (.hasType .creature) (.both (.hasSupertype .legendary)
    (.both (.neg (.subtype (.classified .creature "Villain"))) (.either (.hasColor .red) (.hasColor .white))))

end Qedh
