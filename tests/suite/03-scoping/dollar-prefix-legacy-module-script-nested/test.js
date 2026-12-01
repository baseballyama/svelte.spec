import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.depth","scope.dollar.unchecked"],
	description: "Near miss: two function bodies deep in the module script, $ names are not checked in legacy mode",
	kind: 'compile',
	compileOptions: {runes: false},
	warnings: []
});
