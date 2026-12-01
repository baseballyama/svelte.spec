import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "A declaration tag and a {@const} with the same name in one fragment are rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
