import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.arguments'],
	description: 'The first segment of a component name is an identifier reference',
	kind: 'compile-error',
	error: { code: 'invalid_arguments_usage' }
});
