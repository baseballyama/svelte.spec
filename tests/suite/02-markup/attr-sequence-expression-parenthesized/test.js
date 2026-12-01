import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.sequence-expression"],
	description: "A parenthesized sequence expression is allowed",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<div a=\"2\"></div>"
});
