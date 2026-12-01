import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.static"],
	description: "An expression without reactive dependencies is evaluated at instantiation",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<p>1</p>"
});
