import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.valid","derived.server"],
	description: "A derived declared in a function of the module script that shadows the function name, a derived whose function declares a local variable with the same name, and a derived read by a labeled statement of the instance script, all evaluate as ordinary variables (ported from runtime-runes/derived-name-shadowed, derived-shadowed, labeled-statement-derived)",
	kind: "runtime",
	html: "<p>42 1 correct</p>"
});
