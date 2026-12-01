import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference","scope.dollar.unchecked"],
	description: "Near miss: $ that resolves to an each item is not a global reference",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
