import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.parameter-property'],
	description: 'A parameter property in a class expression of a template expression is rejected',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
