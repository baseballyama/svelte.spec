import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.await"],
	description: "A {@const} at the top level of the then branch may not redeclare the then value",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
