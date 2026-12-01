import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.tag-start","scope.expr.any-expression"],
	description: "Near miss: a parenthesized regular expression literal may start an expression tag",
	kind: 'compile',
	warnings: []
});
