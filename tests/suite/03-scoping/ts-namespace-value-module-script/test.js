import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.namespace'],
	description: 'A namespace with a value declaration is rejected in the module script',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
