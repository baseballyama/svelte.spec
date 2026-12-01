import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.continuation-invalid"],
	description: "An unknown continuation inside an await block is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
