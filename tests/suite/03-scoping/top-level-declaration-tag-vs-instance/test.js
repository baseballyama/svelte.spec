import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-namespace"],
	description: "A top-level declaration tag cannot have the name of an instance declaration",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
