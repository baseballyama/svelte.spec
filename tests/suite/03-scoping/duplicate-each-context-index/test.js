import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "An each block whose context and index have the same name is rejected",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
