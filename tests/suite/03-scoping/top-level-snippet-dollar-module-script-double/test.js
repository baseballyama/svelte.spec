import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-dollar'],
	description: 'A snippet whose name starts with $$ is not visible in the module script',
	kind: 'compile-error',
	error: { code: 'global_reference_invalid' }
});
