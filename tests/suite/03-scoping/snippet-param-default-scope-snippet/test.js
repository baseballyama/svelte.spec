import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.snippet'],
	description: 'A default value of a snippet parameter does not see a snippet of the body',
	kind: 'compile-error',
	error: { code: 'global_reference_invalid' }
});
