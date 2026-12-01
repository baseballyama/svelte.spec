import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.continuation-invalid"],
	description: "Text after else other than if is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
