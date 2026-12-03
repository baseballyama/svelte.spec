import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.name-whitespace"],
	description: "@html glued to its expression ({@htmlfoo}) is rejected with expected_whitespace (ported from compiler-errors/raw-mustaches-whitespace)",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
