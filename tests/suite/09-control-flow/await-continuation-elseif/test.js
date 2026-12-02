import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.continuation-invalid'],
	description: "An else-if continuation tag in an await block is rejected with expected_token (svelte compiler-errors tests else-if-without-if, else-if-before-closing)",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
