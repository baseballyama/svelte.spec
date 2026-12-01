import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference"],
	description: "Near miss: $ as a property, and $$slots, are allowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
