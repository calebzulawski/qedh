import Qedh.Model

namespace Qedh

/-- CR 702.61a,c. Read the derived abilities of spells already on the stack.
The restriction lasts while any such spell has at least one occurrence. -/
def Board.hasSplitSecond (board : Board α) : Bool :=
  board.any fun object => object.zone == .stack && object.values.face.keywords.contains .splitSecond

end Qedh
