import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.snippet-param","scope.assign.allowed"],
	description: "Near miss: a parameter of a nested function that shadows the snippet parameter may be assigned",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
