import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.arguments'],
	description: 'The name of a use: directive is an identifier reference',
	kind: 'compile-error',
	error: { code: 'invalid_arguments_usage' }
});
