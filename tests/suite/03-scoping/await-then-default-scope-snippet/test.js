import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.await'],
	description: 'A default value of a then pattern does not see a snippet of the branch',
	kind: 'compile-error',
	error: { code: 'global_reference_invalid' }
});
