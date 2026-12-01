import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.expression.sequence"],
	description: "A comma expression is accepted in an expression tag and evaluates to its last operand",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>last</p>"
});
