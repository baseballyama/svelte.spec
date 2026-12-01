import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "Two function declarations with the same name in one function body are a duplicate declaration",
	kind: 'compile-error',
	error: { code: "declaration_duplicate" }
});
