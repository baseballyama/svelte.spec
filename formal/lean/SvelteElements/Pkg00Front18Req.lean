/-
  Annex D.12 (SvelteElements), work package 00-front-18: a requirement with its proof
  (conformance.runtime.exports). See Pkg00Front18.lean and
  spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
namespace SvelteElements.Pkg00Front18

/-- A requirement that the models satisfy (conformance.runtime.exports): its id in the
    specification, what it states about the model of the function, and the proof. There is no value for
    a statement that the model does not satisfy. -/
structure Req where
  id : String
  holds : Prop
  proof : holds

/-- The requirement `id` with the statement of the theorem `h` (conformance.runtime.exports). -/
def Req.of (id : String) {p : Prop} (h : p) : Req := ⟨id, p, h⟩

end SvelteElements.Pkg00Front18
