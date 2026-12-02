import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.namespace'],
	description: 'A namespace with a value declaration inside a function of a template expression is rejected',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
