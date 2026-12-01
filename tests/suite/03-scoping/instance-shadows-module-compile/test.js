import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.instance-shadows-module"],
	description: "Near miss: an instance declaration may have the name of a module declaration",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
