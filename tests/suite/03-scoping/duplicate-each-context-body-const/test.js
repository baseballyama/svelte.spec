import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.each"],
	description: "A {@const} at the top level of an each body cannot redeclare the context",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
