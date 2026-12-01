import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.snippet"],
	description: "A {@const} at the top level of a snippet body cannot redeclare a parameter",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
