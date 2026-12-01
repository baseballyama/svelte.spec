import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "Two {@const} tags with the same name in one fragment are rejected",
	kind: 'compile-error',
	error: {code: "declaration_duplicate"}
});
