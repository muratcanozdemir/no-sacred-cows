import Fragmentation.Premises

/-! A decision tree over the six roots.

The tree sorts only the six positions in the table. It asks one root at a time and then checks
every other answer against what was read for the position it has reached, so that a mixture
read for no tradition gets `none` and is not forced onto the nearest leaf. A cell counts as read
only through an atom that a text links to its root (`bridged`). -/

namespace Fragmentation
open Tradition

/-- A respondent's yes or no on each of the six roots. -/
def answers (reckoned alone decree signs latin spiritual : Bool) : Fin 6 → Bool
  | 0 => reckoned | 1 => alone | 2 => decree | 3 => signs | 4 => latin | 5 => spiritual

/-- What was read for a tradition on a root, through a linked atom. -/
def readCell (t : Tradition) (i : Fin 6) : Option Bool :=
  match allA.find? (fun a => bridged a && ((cover a).1 == i) && (sign t a).isSome) with
  | some a => (sign t a).map (xor · (cover a).2)
  | none => none

/-- No answer contradicts a cell that was read. -/
def Fits (p : Fin 6 → Bool) (t : Tradition) : Bool :=
  [(0 : Fin 6), 1, 2, 3, 4, 5].all fun i =>
    match readCell t i with
    | some b => p i == b
    | none => true

/-- The position the questions lead to, before the check. -/
def leaf (p : Fin 6 → Bool) : Tradition :=
  if p 3 = false then mem
  else if p 0 = false then (if p 4 then cath else orth)
  else if p 1 = false then wes
  else if p 2 = false then luth
  else ref

def classify (p : Fin 6 → Bool) : Option Tradition :=
  if Fits p (leaf p) then some (leaf p) else none

/-- The tree never names a position that an answer contradicts. -/
theorem classify_sound (p t) (h : classify p = some t) : Fits p t = true := by
  unfold classify at h
  split at h
  · cases h; assumption
  · cases h

/-- No set of answers fits two positions. -/
theorem fits_unique (a b c d e g : Bool) (s t : Tradition)
    (hs : Fits (answers a b c d e g) s = true) (ht : Fits (answers a b c d e g) t = true) :
    s = t := by
  revert hs ht
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases s <;> cases t <;>
    decide

/-- Answers that fit a position reach it. -/
theorem classify_complete (a b c d e g : Bool) (t : Tradition)
    (h : Fits (answers a b c d e g) t = true) : classify (answers a b c d e g) = some t := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases t <;> decide

/-- Righteousness not reckoned, yet conversion God's alone, with signs that give: no position
read holds it. With `signs` answered no, the Memorialist still fits, since nothing was read of
Zwingli on whether righteousness is reckoned. -/
theorem unreckoned_alone_unplaced (c e g : Bool) :
    classify (answers false true c true e g) = none := by
  cases c <;> cases e <;> cases g <;> decide

/-- The cells the tree cannot check. -/
def unreadCells : List (Tradition × Fin 6) :=
  allT.flatMap fun t => ([0, 1, 2, 3, 4, 5] : List (Fin 6)).filterMap fun i =>
    if (readCell t i).isNone then some (t, i) else none

theorem unreadCells_eq : unreadCells =
    [(luth, 4), (ref, 4), (wes, 4), (mem, 0), (mem, 1), (mem, 2), (mem, 4)] := by decide

end Fragmentation
