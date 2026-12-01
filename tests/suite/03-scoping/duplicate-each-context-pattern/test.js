import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "An each context pattern that declares a name twice is rejected",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
