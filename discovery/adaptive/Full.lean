import Answers
open Learn
set_option maxRecDepth 8000
example : ¬ bad 144 1 := by
 apply witness (n:=0) <;> decide +kernel
example : leastK 144 59 := by
 apply assemble (by decide)
 · exact B144K59.upper
 · apply finiteLower [0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1]
   decide +kernel
example : ¬ bad 104 1 := by
 apply witness (n:=0) <;> decide +kernel
example : leastK 104 4 := by
 apply assemble (by decide)
 · exact B104K4.upper
 · apply finiteLower [0, 0, 0, 1]
   decide +kernel
example : ¬ bad 174 4 := by
 apply witness (n:=0) <;> decide +kernel
example : leastK 174 6 := by
 apply assemble (by decide)
 · exact B174K6.upper
 · apply finiteLower [0, 0, 1, 1, 0, 0]
   decide +kernel
example : ¬ bad 92 1 := by
 apply witness (n:=0) <;> decide +kernel
example : leastK 92 32 := by
 apply assemble (by decide)
 · exact B92K32.upper
 · apply finiteLower [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 2, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]
   decide +kernel
