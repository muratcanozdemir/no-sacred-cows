/-! Tests for when a person is not to be blamed, as conditions on one set of
facts about the time of the act. Sources, with the wording, are in
`literature.md`: Aristotle, *Nicomachean Ethics* III (tr. Ross); M’Naghten’s Case
as quoted in *Kahler v. Kansas*; the Kansas rule upheld there; *Strafgesetzbuch*
§20; Rome Statute art. 31(1)(a)–(b); Model Penal Code §4.01 as state statutes
quoted in *Kahler* give it.

Each test is cut down to the part about knowledge, control and their causes. -/

namespace Responsibility.Capacity

/-- How much of an ability is left. “Impaired” is lacking substantial capacity
without its being destroyed. -/
inductive Level
  | full | impaired | destroyed
  deriving DecidableEq

def Level.gone : Level → Bool
  | .destroyed => true
  | _ => false

def Level.lacking : Level → Bool
  | .full => false
  | _ => true

structure Facts where
  /-- a mental disease or defect -/
  disorder : Bool
  /-- intoxicated, by one who knew or disregarded the risk -/
  selfMade : Bool
  /-- intoxicated through no such fault -/
  blameless : Bool
  /-- did know what he or she was doing -/
  knewNature : Bool
  /-- did know it was wrong -/
  knewWrong : Bool
  /-- capacity to appreciate the nature of the conduct -/
  nature : Level
  /-- capacity to appreciate its wrongness -/
  wrong : Level
  /-- capacity to act accordingly -/
  control : Level
  /-- had the mental state the offence requires -/
  intent : Bool

inductive Test
  | aristotle | mnaghten | kansas | german | rome | modelCode
  deriving DecidableEq

/-- Whether the test excuses. -/
def Test.excuses : Test → Facts → Bool
  | .aristotle, f => !f.knewNature && !f.selfMade
  | .mnaghten, f => f.disorder && (!f.knewNature || !f.knewWrong)
  | .kansas, f => !f.intent
  | .german, f => f.disorder && (f.wrong.gone || f.control.gone)
  | .rome, f => (f.disorder || f.blameless) && (f.nature.gone || f.wrong.gone || f.control.gone)
  | .modelCode, f => f.disorder && (f.wrong.lacking || f.control.lacking)

/-- Everyone the first excuses the second does too, on the facts allowed. -/
def Within (ok : Facts → Prop) (a b : Test) : Prop :=
  ∀ f, ok f → a.excuses f = true → b.excuses f = true

/-! ### With nothing assumed about how the facts hang together -/

def bools : List Bool := [false, true]
def levels : List Level := [.full, .impaired, .destroyed]

def all : List Facts :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c =>
  bools.flatMap fun d => bools.flatMap fun e => levels.flatMap fun x =>
  levels.flatMap fun y => levels.flatMap fun z => bools.map fun i =>
    ⟨a, b, c, d, e, x, y, z, i⟩

theorem mem_all : ∀ f : Facts, f ∈ all
  | ⟨a, b, c, d, e, x, y, z, i⟩ => by
    have hb : ∀ v : Bool, v ∈ bools := by decide
    have hl : ∀ v : Level, v ∈ levels := fun v => by cases v <;> decide
    simp only [all, List.mem_flatMap, List.mem_map]
    exact ⟨a, hb a, b, hb b, c, hb c, d, hb d, e, hb e, x, hl x, y, hl y, z, hl z, i, hb i, rfl⟩

def tests : List Test := [.aristotle, .mnaghten, .kansas, .german, .rome, .modelCode]

def within (ok : Facts → Bool) (a b : Test) : Bool :=
  all.all fun f => !ok f || !a.excuses f || b.excuses f

theorem within_iff (ok : Facts → Bool) (a b : Test) :
    within ok a b = true ↔ Within (fun f => ok f = true) a b := by
  simp only [within, List.all_eq_true, Within]
  constructor
  · intro h f hf ha
    simpa [hf, ha] using h f (mem_all f)
  · intro h f _
    cases hf : ok f <;> cases ha : a.excuses f <;> simp
    exact h f hf ha

/-- The pairs, other than a test with itself, in which the first is within the
second. -/
def inclusions (ok : Facts → Bool) : List (Test × Test) :=
  tests.flatMap fun a => (tests.filter fun b => a != b && within ok a b).map (a, ·)

/-- **Taken at their words, only one test is within any other**: the German one,
within the Rome and Model Code tests. -/
theorem as_worded : inclusions (fun _ => true) =
    [(.german, .rome), (.german, .modelCode)] := by decide +kernel

/-! ### With the bridging premises -/

/-- Not knowing is what a destroyed capacity to appreciate comes to, for a person
with a disorder. M’Naghten asks what was known; the other tests ask what could
be appreciated. Nothing in the texts identifies the two. -/
def KnowingIsCapacity (f : Facts) : Bool :=
  !f.disorder || (f.knewNature == !f.nature.gone && f.knewWrong == !f.wrong.gone)

/-- One who does not know what he is doing cannot know that it is wrong
(*Clark v. Arizona*). -/
def NatureBeforeWrong (f : Facts) : Bool :=
  (f.knewNature || !f.knewWrong) && (!f.nature.gone || f.wrong.gone)

/-- Not knowing what one is doing is lacking the required intent. *Kahler* says
the two correspond “roughly”, “for many offenses”. -/
def IgnoranceNegatesIntent (f : Facts) : Bool := f.knewNature || !f.intent

/-- Reading knowing as capacity puts M’Naghten within the Rome test. -/
theorem knowing_read_as_capacity : inclusions KnowingIsCapacity =
    [(.mnaghten, .rome), (.german, .rome), (.german, .modelCode)] := by decide +kernel

/-- Nature before wrong does nothing by itself. -/
theorem nature_before_wrong_alone : inclusions NatureBeforeWrong =
    [(.german, .rome), (.german, .modelCode)] := by decide +kernel

/-- **With both, M’Naghten is within the German test**, which is within the Rome
and Model Code tests: knowledge, then knowledge or control, then lower
thresholds. None of the converses holds. -/
theorem both_bridges : inclusions (fun f => KnowingIsCapacity f && NatureBeforeWrong f) =
    [(.mnaghten, .german), (.mnaghten, .rome), (.mnaghten, .modelCode), (.german, .rome),
      (.german, .modelCode)] := by decide +kernel

/-- Setting blameless intoxication aside, the Rome and German tests are one, and
both are within the Model Code. -/
theorem without_intoxication :
    inclusions (fun f => KnowingIsCapacity f && NatureBeforeWrong f && !f.blameless) =
    [(.mnaghten, .german), (.mnaghten, .rome), (.mnaghten, .modelCode), (.german, .rome),
      (.german, .modelCode), (.rome, .german), (.rome, .modelCode)] := by decide +kernel

/-- Aristotle’s excuse comes within the Kansas rule once not knowing what one
does removes the intent. That premise is enough by itself. -/
theorem aristotle_within_kansas : inclusions IgnoranceNegatesIntent =
    [(.aristotle, .kansas), (.german, .rome), (.german, .modelCode)] := by decide +kernel

/-- Kansas stays apart from M’Naghten even when ignorance negates intent: the
man who kills because he believes a dog ordered it has the intent. -/
def dogOrdered : Facts := ⟨true, false, false, true, false, .full, .destroyed, .full, true⟩

theorem dog : Test.mnaghten.excuses dogOrdered = true ∧ Test.kansas.excuses dogOrdered = false ∧
    IgnoranceNegatesIntent dogOrdered = true := by decide

/-- The cognitive limb of M’Naghten adds nothing to the moral one, given that
nature comes before wrong. This is the holding in *Clark*. -/
theorem clark (f : Facts) (h : NatureBeforeWrong f = true) :
    Test.mnaghten.excuses f = (f.disorder && !f.knewWrong) := by
  have : f.knewNature = false → f.knewWrong = false := by
    intro hn
    simp [NatureBeforeWrong, hn] at h
    exact h.1
  cases hn : f.knewNature <;> simp_all [Test.excuses]

/-- Capacity to know without knowing: excused by no knowledge test, and someone
who could have known but did not is where M’Naghten and the German test part. -/
def couldHaveKnown : Facts := ⟨true, false, false, true, false, .full, .full, .full, true⟩

theorem knowing_is_not_capacity : Test.mnaghten.excuses couldHaveKnown = true ∧
    Test.german.excuses couldHaveKnown = false ∧ Test.modelCode.excuses couldHaveKnown = false := by
  decide

end Responsibility.Capacity
