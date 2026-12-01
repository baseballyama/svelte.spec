import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "A declaration tag at the top level of a snippet body cannot redeclare a parameter",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "declaration_duplicate"}
});
