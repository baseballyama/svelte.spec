import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.invalid.accessor'],
	description: 'Auto-accessor fields are rejected in the module script',
	kind: 'compile-error',
	error: { code: 'typescript_invalid_feature' }
});
