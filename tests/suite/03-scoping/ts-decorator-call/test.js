import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.decorator'],
	description: 'A decorator whose expression is a call is rejected',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
