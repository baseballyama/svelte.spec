import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.namespace"],
	description: "A module declaration with a value declaration is rejected",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
