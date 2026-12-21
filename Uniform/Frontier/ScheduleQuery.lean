module

public import Uniform.Frontier.StrongLP
public import Uniform.Frontier.DecisionInput

@[expose] public section


/-!
Schedule queries in the input format of the rational solver. Count the
columns from pieces and requests, so even an empty matrix has a width.
The same context can be reused when packing the solver output.
-/
namespace WTAP.Frontier.ScheduleQuery
open WTAP.Time ScheduleData Trimming Turing.MultiTapeTM ComputableInPolyTime

/-- Column count followed by row count, both in unary. Each piece
contributes four choices and one budget row. Each request contributes
one slack column and one row. -/
def dimensions (x : Context) : ℕ × ℕ :=
  (x.2.2.length * choices.length + (addresses x).length,
    x.2.2.length + (addresses x).length)

def data (select : Context → Pricing) (x : Context) : Decision.Data :=
  ((dimensions x).1, system (x,select x))

def selected (select : Context → Pricing) := data select ∘ context
def elementary := selected (fun _ => (false,[]))
def strong := selected Selection.select

theorem dimensions_time :
    ComputableInPolyTime dimensions contextEnc (encProd encUnary encUnary) := by
  have p := (length_list rowEnc).comp (id' (encIn := contextEnc)).snd'.snd'
  have r := (length_list addressEnc).comp addresses_time
  exact (unary_add.comp ((unary_mul' p (const choices.length)).prod r)).prod
    (unary_add.comp (p.prod r))

theorem raw_dimensions_time :
    ComputableInPolyTime (dimensions ∘ context) encBits (encProd encUnary encUnary) :=
  dimensions_time.comp context_time

theorem data_time {select : Context → Pricing}
    (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (data select) contextEnc Decision.dataEnc :=
  dimensions_time.fst'.prod (system_time.comp (id'.prod h))

theorem selected_time {select : Context → Pricing}
    (h : ComputableInPolyTime select contextEnc pricingEnc) :
    ComputableInPolyTime (selected select) encBits Decision.dataEnc :=
  (data_time h).comp context_time

theorem elementary_time : ComputableInPolyTime elementary encBits Decision.dataEnc :=
  selected_time (const (false,[]))

theorem strong_time : ComputableInPolyTime strong encBits Decision.dataEnc :=
  selected_time Selection.select_time

variable (I : Input)

theorem dimensions_spec :
    dimensions (context I.raw) = ((columns I).length,(rows I).length) := by
  have h : ((pieces I).product choices).length = (pieces I).length * choices.length :=
    List.length_product (pieces I) choices
  simp only [dimensions,pieces_spec,addresses_spec,columns,rows,both,List.length_append,
    List.length_map,h]

variable [DecidableEq (Piece I)]

theorem selected_spec (m : Schedule.Mode (Fin I.e)) {select : Context → Pricing}
    (h : select (context I.raw) = pricing I m) :
    selected select I.raw =
      Decision.encode (columns I) (rows I) ((table I).compile m).system := by
  change ((dimensions (context I.raw)).1,selectedLP select I.raw) = _
  rw [dimensions_spec,selectedLP_spec I m h]
  rfl

theorem elementary_spec :
    elementary I.raw =
      Decision.encode (columns I) (rows I) ((table I).compile .elementary).system :=
  selected_spec I .elementary rfl

theorem strong_spec :
    strong I.raw =
      Decision.encode (columns I) (rows I) ((table I).compile (Selection.strongMode I)).system :=
  selected_spec I (Selection.strongMode I) (Selection.select_spec I)

#print axioms raw_dimensions_time
#print axioms dimensions_spec
#print axioms elementary_time
#print axioms elementary_spec
#print axioms strong_time
#print axioms strong_spec
end WTAP.Frontier.ScheduleQuery
