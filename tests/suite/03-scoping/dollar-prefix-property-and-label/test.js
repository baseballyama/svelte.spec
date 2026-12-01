import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked"],
	description: "Near miss: property names, class field names and labels are not bindings",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
