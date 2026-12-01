import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "Near miss: arguments inside a function declaration, method or function expression is allowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
