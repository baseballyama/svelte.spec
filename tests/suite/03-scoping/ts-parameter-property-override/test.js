import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.invalid.parameter-property"],
	description: "An override parameter property is rejected (reference defect: erased instead)",
	kind: 'compile-error',
	error: {code: "typescript_invalid_feature"}
});
