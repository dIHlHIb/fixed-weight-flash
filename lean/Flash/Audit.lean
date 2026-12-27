import Flash.Examples
/-!
Prints the final statements and the axioms behind them. Expected for each: `propext`,
`Classical.choice`, `Quot.sound` and nothing else.
-/
open Flash
#check @main
#check @theorem1
#check @paper_constants
#check @efficiency
#check @efficiency_tends_to_one
#check @choose_counts
#check @balanced
#print axioms Flash.main
#print axioms Flash.theorem1
#print axioms Flash.paper_constants
#print axioms Flash.efficiency
#print axioms Flash.efficiency_tends_to_one
#print axioms Flash.choose_counts
#print axioms Flash.balanced
#print axioms Flash.code_three
#print axioms Flash.not_code_two
#print axioms Flash.four_ten_thousand
#print axioms Flash.IsCode.seam
#print axioms Flash.four_966
