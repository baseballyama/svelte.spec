import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.accessor"],
	description: "Auto-accessor fields are rejected",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
