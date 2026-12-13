import Qedh.Model

namespace Qedh

/-- CR 702.9, 702.13, 702.17, 702.28, 702.31, 702.36, 702.118.
All pairwise restrictions must permit the block. Read current characteristics
on both creatures at declaration. Membership makes repeated keywords redundant. -/
def Object.evasionAllowsBlock (attacker blocker : Object α) : Bool :=
  let attacksWith := attacker.values.face.keywords.contains
  let blocksWith := blocker.values.face.keywords.contains
  let artifact := blocker.values.face.types.contains .artifact
  let blockerColors := blocker.values.face.colors
  let sharesColor := attacker.values.face.colors.any blockerColors.contains
  (!attacksWith .flying || blocksWith .flying || blocksWith .reach) &&
    (attacksWith .shadow == blocksWith .shadow) &&
    (!attacksWith .intimidate || artifact || sharesColor) &&
    (!attacksWith .horsemanship || blocksWith .horsemanship) &&
    (!attacksWith .fear || artifact || blockerColors.contains .black) &&
    (!attacksWith .skulk || blocker.creatureStats.any (fun b =>
      attacker.creatureStats.any (fun a => b.power ≤ a.power)))

end Qedh
