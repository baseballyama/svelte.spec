/-
  Annex D.5 (SvelteStatic), work package 00-front-09: how the runtime reports its errors and warnings
  to the host (sec-diagnostic-codes-runtime-errors, sec-diagnostic-codes-runtime-warnings).

  The models of the runtime report codes. Here a report becomes what a program can observe: a warning
  is a call of `console.warn` with a list of arguments, an error is a thrown object with a `name` and a
  `message`. The representation is implementation-defined (Annex E); the functions `warnArgs` and
  `errorObject` are the one that the clause describes for the reference implementation, and the message
  is any String. `codeOfWarning` and `codeOfError` determine the code again, from the arguments or the
  object alone: they are given neither the mode nor the runtime.
-/
import SvelteStatic.Pkg00Front08Catalogue

namespace SvelteStatic.Pkg00Front09

open SvelteStatic.Pkg00Front08 SvelteStatic.RowsRuntime

/-! ## Texts -/

/-- `s` without the prefix `p`, if it has it. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | a :: p, b :: s => if a = b then stripPrefix p s else none

theorem stripPrefix_append (p s : List Char) : stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [stripPrefix] using ih

/-- A character of a code after the first one (conformance.diag.code-form). -/
def codeChar (c : Char) : Bool := decide (Lower c ∨ Digit c ∨ c = '_')

/-- The first characters that can be in a code. -/
def firstCode (s : List Char) : String := String.ofList (s.takeWhile codeChar)

/-- The code `s`, if it has the form of a code. -/
def asCode (s : String) : Option String := if codeForm s then some s else none

/-! ## The representation -/

/-- The URL that ends in the code. -/
def urlPrefix : String := "https://svelte.dev/e/"

/-- Which part of the runtime throws: the client runtime, the code shared by client and server, or the
    server runtime (the NOTE of sec-diagnostic-codes-runtime-errors). -/
inductive Side where
  | client
  | shared
  | server
deriving Repr, DecidableEq

/-- A thrown object, as far as the code can be determined from it. -/
structure ErrorObject where
  name : String
  message : String
deriving Repr, DecidableEq

/-- The object thrown for the code `code` (the NOTE of sec-diagnostic-codes-runtime-errors): the code, a
    message and the URL, or, for the client and the shared code in production mode, only the URL. -/
def errorObject (side : Side) (dev : Bool) (msg code : String) : ErrorObject :=
  if dev || decide (side = .server) then
    ⟨"Svelte error", code ++ "\n" ++ msg ++ "\n" ++ urlPrefix ++ code⟩
  else ⟨"Error", urlPrefix ++ code⟩

/-- The arguments of `console.warn` for the code `code` (conformance.diag.runtime-warning). -/
def warnArgs (dev : Bool) (msg code : String) : List String :=
  if dev then
    ["%c[svelte] " ++ code ++ "\n%c" ++ msg ++ "\n" ++ urlPrefix ++ code, "font-weight: bold", "font-weight: normal"]
  else [urlPrefix ++ code]

/-- The code of a thrown object, from the object alone. -/
def codeOfError (e : ErrorObject) : Option String :=
  if e.name = "Svelte error" then asCode (firstCode e.message.toList)
  else (stripPrefix urlPrefix.toList e.message.toList).bind fun s => asCode (String.ofList s)

/-- The code of a call of `console.warn`, from its arguments alone; `none` for a call that is not a warning
    of the runtime. -/
def codeOfWarning : List String → Option String
  | [] => none
  | a :: _ => match stripPrefix "%c[svelte] ".toList a.toList with
    | some s => asCode (firstCode s)
    | none => (stripPrefix urlPrefix.toList a.toList).bind fun s => asCode (String.ofList s)

/-! ## The code can be determined -/

theorem codeForm_chars {c : String} (h : codeForm c = true) : ∀ x ∈ c.toList, codeChar x = true := by
  unfold codeForm at h
  split at h
  · cases h
  · rename_i x xs heq
    rw [Bool.and_eq_true] at h
    rw [heq]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact decide_eq_true (.inl (of_decide_eq_true h.1))
    · exact List.all_eq_true.mp h.2 y hy

theorem takeWhile_stop {p : Char → Bool} {a : List Char} (h : ∀ x ∈ a, p x = true) {b : Char} (hb : p b = false)
    (l : List Char) : (a ++ b :: l).takeWhile p = a := by
  induction a with
  | nil => simp [hb]
  | cons x a ih =>
    simp only [List.cons_append, List.takeWhile_cons, h x (by simp), ite_true]
    rw [ih fun y hy => h y (by simp [hy])]

theorem firstCode_of {c : String} (h : codeForm c = true) (l : List Char) :
    firstCode (c.toList ++ '\n' :: l) = c := by
  rw [firstCode, takeWhile_stop (codeForm_chars h) (by decide)]
  exact String.ofList_toList

/-- **conformance.diag.runtime-error**, the object: whichever runtime throws, in development and in production
    mode, and whatever the message is, the code can be determined from the thrown object. -/
theorem code_of_error (side : Side) (dev : Bool) (msg : String) {code : String} (h : codeForm code = true) :
    codeOfError (errorObject side dev msg code) = some code := by
  unfold errorObject
  split
  · have e : (code ++ "\n" ++ msg ++ "\n" ++ urlPrefix ++ code).toList =
        code.toList ++ '\n' :: (msg ++ "\n" ++ urlPrefix ++ code).toList := by
      simp only [String.toList_append, List.append_assoc]; rfl
    simp only [codeOfError, ite_true]
    rw [e, firstCode_of h, asCode, ite_eq_left h]
  · have ne : ¬ ("Error" = "Svelte error") := by decide
    simp only [codeOfError, ite_eq_right ne, String.toList_append]
    rw [stripPrefix_append]
    simp only [Option.bind_some, String.ofList_toList, asCode, h, ite_true]

/-- **conformance.diag.runtime-warning**, the call: in both modes and whatever the message is, the code can be
    determined from the arguments of the call. -/
theorem code_of_warning (dev : Bool) (msg : String) {code : String} (h : codeForm code = true) :
    codeOfWarning (warnArgs dev msg code) = some code := by
  cases dev with
  | true =>
    have e : ("%c[svelte] " ++ code ++ "\n%c" ++ msg ++ "\n" ++ urlPrefix ++ code).toList =
        "%c[svelte] ".toList ++ (code.toList ++ '\n' :: ("%c" ++ msg ++ "\n" ++ urlPrefix ++ code).toList) := by
      simp only [String.toList_append, List.append_assoc]; rfl
    simp only [warnArgs, ite_true, codeOfWarning]
    rw [e, stripPrefix_append]
    simp only
    rw [firstCode_of h, asCode, ite_eq_left h]
  | false =>
    have e : stripPrefix "%c[svelte] ".toList (urlPrefix ++ code).toList = none := by
      rw [String.toList_append]; rfl
    simp only [warnArgs, Bool.false_eq_true, ite_false, codeOfWarning]
    rw [e]
    simp only [String.toList_append]
    rw [stripPrefix_append]
    simp only [Option.bind_some, String.ofList_toList, asCode, h, ite_true]

/-! ## The codes of the document, by mode -/

/-- A code of the catalogue of Annex C: the entry. -/
def entry? (kind : RtKind) (code : String) : Option Entry :=
  catalogue.find? fun e => decide (e.kind = kind) && e.code == code

/-- Whether an entry is reported in a mode, from the column "Mode" of Annex C: `dev` in development mode,
    `prod` in production mode, `dev, prod` in both. -/
def inMode (dev : Bool) (mode : String) : Bool :=
  if dev then mode == "dev" || mode == "dev, prod" else mode == "prod" || mode == "dev, prod"

/-- The document defines the warning `code`, and does not forbid it in the mode `dev`: a development-only
    warning is not allowed in production mode. -/
def warnsIn (dev : Bool) (code : String) : Bool :=
  match entry? .warning code with
  | some e => inMode dev e.mode
  | none => false

/-- The document defines the runtime error `code`. -/
def isError (code : String) : Bool := (entry? .error code).isSome

/-- The warnings that the document specifies as development-only. -/
def devOnly : List String := (catalogue.filter fun e => decide (e.kind = .warning) && e.mode == "dev").map (·.code)

/-- The runtime warnings of the document. -/
def warningCodes : List String := (catalogue.filter fun e => decide (e.kind = .warning)).map (·.code)

/-- The runtime errors of the document. -/
def errorCodes : List String := (catalogue.filter fun e => decide (e.kind = .error)).map (·.code)

theorem entry_mem {k : RtKind} {code : String} {e : Entry} (h : entry? k code = some e) :
    e ∈ catalogue ∧ e.kind = k ∧ e.code = code := by
  have h1 := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1⟩

theorem warnsIn_mem {dev : Bool} {code : String} (h : warnsIn dev code = true) : code ∈ warningCodes := by
  unfold warnsIn at h
  split at h
  · rename_i e he
    obtain ⟨h1, h2, rfl⟩ := entry_mem he
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨h1, by simp [h2]⟩, rfl⟩
  · cases h

theorem isError_mem {code : String} (h : isError code = true) : code ∈ errorCodes := by
  unfold isError at h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2, rfl⟩ := entry_mem he
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨h1, by simp [h2]⟩, rfl⟩

/-- A development-only warning is not allowed in production mode. -/
theorem devOnly_prod : ∀ c ∈ devOnly, warnsIn false c = false := by decide +kernel

/-- Every warning of the document is allowed in one of the modes, a development-only one in development mode. -/
theorem devOnly_dev : ∀ c ∈ devOnly, warnsIn true c = true := by decide +kernel

theorem warnings_form : ∀ c ∈ warningCodes, codeForm c = true := by decide +kernel
theorem errors_form : ∀ c ∈ errorCodes, codeForm c = true := by decide +kernel

/-! ## Reports and the host -/

/-- What the runtime reports during a run, by its code. -/
inductive Report where
  | warn (code : String)
  | error (code : String)
deriving Repr, DecidableEq

/-- What a program observes: a call of `console.warn` with its arguments, or a thrown object. -/
inductive HostEvent where
  | consoleWarn (args : List String)
  | throw (e : ErrorObject)
deriving Repr, DecidableEq

/-- The runtime, on the side `side`, carries out a report; `msg` writes the message of a code. -/
def Report.perform (side : Side) (dev : Bool) (msg : String → String) : Report → HostEvent
  | .warn c => .consoleWarn (warnArgs dev (msg c) c)
  | .error c => .throw (errorObject side dev (msg c) c)

/-- The code of what the program observes, and whether it was a warning. -/
def HostEvent.read : HostEvent → Option Report
  | .consoleWarn args => (codeOfWarning args).map .warn
  | .throw e => (codeOfError e).map .error

/-- What the document allows the runtime to report in a mode: a warning that it defines, which is not
    development-only in production mode, or a runtime error that it defines. -/
def Allowed (dev : Bool) : Report → Prop
  | .warn c => warnsIn dev c = true
  | .error c => isError c = true

instance (dev : Bool) (r : Report) : Decidable (Allowed dev r) := by
  cases r <;> unfold Allowed <;> infer_instance

/-- The code can be read again from what the program observes. -/
theorem read_perform (side : Side) (dev : Bool) (msg : String → String) {r : Report} (h : Allowed dev r) :
    (r.perform side dev msg).read = some r := by
  cases r with
  | warn c =>
    simp only [Report.perform, HostEvent.read]
    rw [code_of_warning dev (msg c) (warnings_form c (warnsIn_mem h))]; rfl
  | error c =>
    simp only [Report.perform, HostEvent.read]
    rw [code_of_error side dev (msg c) (errors_form c (isError_mem h))]; rfl

/-- The whole trace can be read again, in order: one observation for each report. -/
theorem read_trace (side : Side) (dev : Bool) (msg : String → String) :
    ∀ (t : List Report), (∀ r ∈ t, Allowed dev r) → (t.map (·.perform side dev msg)).map (·.read) = t.map some
  | [], _ => rfl
  | r :: t, h => by
    simp only [List.map_cons]
    rw [read_perform side dev msg (h r (by simp)), read_trace side dev msg t fun x hx => h x (by simp [hx])]

end SvelteStatic.Pkg00Front09
