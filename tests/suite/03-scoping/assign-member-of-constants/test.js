import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.allowed"],
	description: "Near miss: assigning members of constants, each items and snippet parameters is allowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
