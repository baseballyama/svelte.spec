import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.enum"],
	description: "Enums are rejected in template expressions",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
