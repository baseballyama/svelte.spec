import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "Near miss: a property named arguments is not a reference",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
