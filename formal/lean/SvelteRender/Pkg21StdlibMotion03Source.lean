/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03 (sec-svelte-transition): the functions of
  src/transition/index.js of svelte 5.59.2 as terms of Pkg21StdlibMotion03.lean, and the calls of them.

  tools/lean-packages/21-stdlib-motion-03.js parses the file of the reference and fails if a term here
  is not the parsed one (tools/lean-packages/lib/transition-ast.js, which also wrote these terms).
-/
import SvelteRender.Pkg21StdlibMotion03

namespace SvelteRender
namespace Pkg21StdlibMotion03

/-- blur (sec-transition-blur; lib.transition.blur.config, lib.transition.blur.css). -/
def blurFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.lit 400 0)), ("easing", (.fn "cubic_in_out")), ("amount", (.lit 5 0)), ("opacity", (.lit 0 0))],
    body := (.let_ "style" (.computedStyle (.var "node"))
  (.let_ "target_opacity" (.plus (.mem (.var "style") "opacity"))
  (.let_ "f" (.cond (.seq (.mem (.var "style") "filter") (.str "none")) (.str "") (.mem (.var "style") "filter"))
  (.let_ "od" (.mul (.var "target_opacity") (.sub (.lit 1 0) (.var "opacity")))
  (.split "value" "unit" (.var "amount")
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["_t", "u"] (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.str "opacity: ") (.sub (.var "target_opacity") (.mul (.var "od") (.var "u")))) (.str "; filter: ")) (.var "f")) (.str " blur(")) (.mul (.var "u") (.var "value"))) (.var "unit")) (.str ");")))])))))) }

/-- fade (sec-transition-fade; lib.transition.fade.config, lib.transition.fade.css). -/
def fadeFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.lit 400 0)), ("easing", (.fn "linear"))],
    body := (.let_ "o" (.plus (.mem (.computedStyle (.var "node")) "opacity"))
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["t"] (.cat (.str "opacity: ") (.mul (.var "t") (.var "o"))))])) }

/-- fly (sec-transition-fly; lib.transition.fly.config, lib.transition.fly.css). -/
def flyFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.lit 400 0)), ("easing", (.fn "cubic_out")), ("x", (.lit 0 0)), ("y", (.lit 0 0)), ("opacity", (.lit 0 0))],
    body := (.let_ "style" (.computedStyle (.var "node"))
  (.let_ "target_opacity" (.plus (.mem (.var "style") "opacity"))
  (.let_ "transform" (.cond (.seq (.mem (.var "style") "transform") (.str "none")) (.str "") (.mem (.var "style") "transform"))
  (.let_ "od" (.mul (.var "target_opacity") (.sub (.lit 1 0) (.var "opacity")))
  (.split "x_value" "x_unit" (.var "x")
  (.split "y_value" "y_unit" (.var "y")
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["t", "u"] (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.str "\n\t\t\ttransform: ") (.var "transform")) (.str " translate(")) (.mul (.sub (.lit 1 0) (.var "t")) (.var "x_value"))) (.var "x_unit")) (.str ", ")) (.mul (.sub (.lit 1 0) (.var "t")) (.var "y_value"))) (.var "y_unit")) (.str ");\n\t\t\topacity: ")) (.sub (.var "target_opacity") (.mul (.var "od") (.var "u")))))]))))))) }

/-- slide (sec-transition-slide). -/
def slideFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.lit 400 0)), ("easing", (.fn "cubic_out")), ("axis", (.str "y"))],
    body := (.let_ "style" (.computedStyle (.var "node"))
  (.warnDisplay
  (.let_ "opacity" (.plus (.mem (.var "style") "opacity"))
  (.let_ "primary_property" (.cond (.seq (.var "axis") (.str "y")) (.str "height") (.str "width"))
  (.let_ "primary_property_value" (.parseFloat (.memAt (.var "style") (.var "primary_property")))
  (.let_ "secondary_properties" (.cond (.seq (.var "axis") (.str "y")) (.strs ["top", "bottom"]) (.strs ["left", "right"]))
  (.let_ "capitalized_secondary_properties" (.mapS "e" (.cat (.cat (.str "") (.upper (.item (.var "e") 0))) (.slice1 (.var "e"))) (.var "secondary_properties"))
  (.let_ "padding_start_value" (.parseFloat (.memAt (.var "style") (.cat (.str "padding") (.item (.var "capitalized_secondary_properties") 0))))
  (.let_ "padding_end_value" (.parseFloat (.memAt (.var "style") (.cat (.str "padding") (.item (.var "capitalized_secondary_properties") 1))))
  (.let_ "margin_start_value" (.parseFloat (.memAt (.var "style") (.cat (.str "margin") (.item (.var "capitalized_secondary_properties") 0))))
  (.let_ "margin_end_value" (.parseFloat (.memAt (.var "style") (.cat (.str "margin") (.item (.var "capitalized_secondary_properties") 1))))
  (.let_ "border_width_start_value" (.parseFloat (.memAt (.var "style") (.cat (.cat (.str "border") (.item (.var "capitalized_secondary_properties") 0)) (.str "Width"))))
  (.let_ "border_width_end_value" (.parseFloat (.memAt (.var "style") (.cat (.cat (.str "border") (.item (.var "capitalized_secondary_properties") 1)) (.str "Width"))))
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["t"] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.str "overflow: hidden;") (.cat (.cat (.str "opacity: ") (.mul (.min (.mul (.var "t") (.lit 20 0)) (.lit 1 0)) (.var "opacity"))) (.str ";"))) (.dim (.var "primary_property") (.var "primary_property_value") (.var "t"))) (.dim (.cat (.str "padding-") (.item (.var "secondary_properties") 0)) (.var "padding_start_value") (.var "t"))) (.dim (.cat (.str "padding-") (.item (.var "secondary_properties") 1)) (.var "padding_end_value") (.var "t"))) (.dim (.cat (.str "margin-") (.item (.var "secondary_properties") 0)) (.var "margin_start_value") (.var "t"))) (.dim (.cat (.str "margin-") (.item (.var "secondary_properties") 1)) (.var "margin_end_value") (.var "t"))) (.dim (.cat (.cat (.str "border-") (.item (.var "secondary_properties") 0)) (.str "-width")) (.var "border_width_start_value") (.var "t"))) (.dim (.cat (.cat (.str "border-") (.item (.var "secondary_properties") 1)) (.str "-width")) (.var "border_width_end_value") (.var "t"))) (.cat (.cat (.str "min-") (.var "primary_property")) (.str ": 0"))))])))))))))))))) }

/-- scale (sec-transition-scale; lib.transition.scale.config, lib.transition.scale.css). -/
def scaleFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.lit 400 0)), ("easing", (.fn "cubic_out")), ("start", (.lit 0 0)), ("opacity", (.lit 0 0))],
    body := (.let_ "style" (.computedStyle (.var "node"))
  (.let_ "target_opacity" (.plus (.mem (.var "style") "opacity"))
  (.let_ "transform" (.cond (.seq (.mem (.var "style") "transform") (.str "none")) (.str "") (.mem (.var "style") "transform"))
  (.let_ "sd" (.sub (.lit 1 0) (.var "start"))
  (.let_ "od" (.mul (.var "target_opacity") (.sub (.lit 1 0) (.var "opacity")))
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["_t", "u"] (.cat (.cat (.cat (.cat (.cat (.cat (.str "\n\t\t\ttransform: ") (.var "transform")) (.str " scale(")) (.sub (.lit 1 0) (.mul (.var "sd") (.var "u")))) (.str ");\n\t\t\topacity: ")) (.sub (.var "target_opacity") (.mul (.var "od") (.var "u")))) (.str "\n\t\t")))])))))) }

/-- draw (sec-transition-draw). -/
def drawFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("speed", .undef), ("duration", .undef), ("easing", (.fn "cubic_in_out"))],
    body := (.let_ "len" (.totalLength (.var "node"))
  (.let_ "style" (.computedStyle (.var "node"))
  (.ifs (.sne (.mem (.var "style") "strokeLinecap") (.str "butt"))
  (.set "len" (.add (.var "len") (.parseInt (.mem (.var "style") "strokeWidth")))
  .done)
  .done
  (.ifs (.seq (.var "duration") .undef)
  (.ifs (.seq (.var "speed") .undef)
  (.set "duration" (.lit 800 0)
  .done)
  (.set "duration" (.div (.var "len") (.var "speed"))
  .done)
  .done)
  (.ifs (.isFn (.var "duration"))
  (.set "duration" (.call (.var "duration") (.var "len"))
  .done)
  .done
  .done)
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.var "duration")),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["_", "u"] (.cat (.cat (.cat (.cat (.str "\n\t\t\tstroke-dasharray: ") (.var "len")) (.str ";\n\t\t\tstroke-dashoffset: ")) (.mul (.var "u") (.var "len"))) (.str ";\n\t\t")))]))))) }

/-- The inner function `crossfade(from_node, node, params)` (sec-crossfadeconfiguration), whose parameters are
    those of the merged object. -/
def crossfadeFn : Fn :=
  { params := [("delay", (.lit 0 0)), ("duration", (.fn "crossfade_duration")), ("easing", (.fn "cubic_out"))],
    body := (.let_ "from" (.boundingRect (.var "from_node"))
  (.let_ "to" (.boundingRect (.var "node"))
  (.let_ "dx" (.sub (.mem (.var "from") "left") (.mem (.var "to") "left"))
  (.let_ "dy" (.sub (.mem (.var "from") "top") (.mem (.var "to") "top"))
  (.let_ "dw" (.div (.mem (.var "from") "width") (.mem (.var "to") "width"))
  (.let_ "dh" (.div (.mem (.var "from") "height") (.mem (.var "to") "height"))
  (.let_ "d" (.sqrt (.add (.mul (.var "dx") (.var "dx")) (.mul (.var "dy") (.var "dy"))))
  (.let_ "style" (.computedStyle (.var "node"))
  (.let_ "transform" (.cond (.seq (.mem (.var "style") "transform") (.str "none")) (.str "") (.mem (.var "style") "transform"))
  (.let_ "opacity" (.plus (.mem (.var "style") "opacity"))
  (.ret [("delay", .ex (.var "delay")),
  ("duration", .ex (.cond (.isFn (.var "duration")) (.call (.var "duration") (.var "d")) (.var "duration"))),
  ("easing", .ex (.var "easing")),
  ("css", .arrow ["t", "u"] (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.cat (.str "\n\t\t\t   opacity: ") (.mul (.var "t") (.var "opacity"))) (.str ";\n\t\t\t   transform-origin: top left;\n\t\t\t   transform: ")) (.var "transform")) (.str " translate(")) (.mul (.var "u") (.var "dx"))) (.str "px,")) (.mul (.var "u") (.var "dy"))) (.str "px) scale(")) (.add (.var "t") (.mul (.sub (.lit 1 0) (.var "t")) (.var "dw")))) (.str ", ")) (.add (.var "t") (.mul (.sub (.lit 1 0) (.var "t")) (.var "dh")))) (.str ");\n\t\t   ")))]))))))))))) }

/-- The functions of the reference by name; `crossfade` is the inner function that makes the
    configuration of a counterpart (sec-svelte-transition). -/
def reference : String → Option Fn
  | "blur" => some blurFn
  | "fade" => some fadeFn
  | "fly" => some flyFn
  | "slide" => some slideFn
  | "scale" => some scaleFn
  | "draw" => some drawFn
  | "crossfade" => some crossfadeFn
  | _ => none

/-- A call `f(node, params)` of an exported transition function (sec-transition-common): the
    parameter is `{ ... } = {}`, so `undefined` is an empty object, and `null` throws (`none`). -/
def transition (J : Js) (W : World) (f : String) (n : Nat) (a : Arg) : Option Config :=
  match reference f, a with
  | some fn, .undef => callFn J W fn [("node", .node n)] fun _ => .undef
  | some fn, .obj g => callFn J W fn [("node", .node n)] g
  | _, _ => none

/-- `crossfade(from_node, node, params)` inside the function `crossfade` called with `defaults`
    (sec-crossfadeconfiguration): the parameters are read from
    `assign(assign({}, defaults), params)`. -/
def crossfadeConfiguration (J : Js) (W : World) (other n : Nat) (defaults ps : List (String × Val)) : Option Config :=
  callFn J W crossfadeFn [("node", .node n), ("from_node", .node other)] (getP (assign (assign [] defaults) ps))

end Pkg21StdlibMotion03
end SvelteRender
