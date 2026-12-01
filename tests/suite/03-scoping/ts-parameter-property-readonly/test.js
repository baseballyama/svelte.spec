import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.parameter-property"],
	description: "A readonly parameter property is rejected",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
