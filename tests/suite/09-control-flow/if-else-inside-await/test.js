import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.continuation-invalid'],
	description: "An else continuation tag whose innermost open construct is an await block inside an if block is rejected with expected_token (svelte compiler-errors test else-before-closing-2)",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
