import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.decorator'],
	description: 'A decorator in a template expression is rejected',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
