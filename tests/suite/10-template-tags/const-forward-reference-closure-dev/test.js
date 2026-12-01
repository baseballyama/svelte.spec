import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.value", "const.forward-reference-runes"],
	description: "In runes mode, a closure in a const tag initializer that reads a later const tag of the same fragment after it has been initialized sees its value (development mode)",
	kind: "runtime",
	compileOptions: {"runes":true,"dev":true},
	html: "<p>1</p>"
});
