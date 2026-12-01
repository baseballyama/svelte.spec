import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.expression","attr.eval.concatenation"],
	description: "`{` in a value starts an expression whose extent is its matching `}`; a regular expression literal is allowed",
	kind: "runtime",
	html: "<div a=\"1-b-}\"></div>"
});
