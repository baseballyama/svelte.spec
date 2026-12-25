import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.arguments'],
	description: 'arguments in a default value of an each context pattern',
	kind: 'compile-error',
	error: { code: 'invalid_arguments_usage' }
});
