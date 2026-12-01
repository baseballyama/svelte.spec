import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.enum"],
	description: "const enums are rejected",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
