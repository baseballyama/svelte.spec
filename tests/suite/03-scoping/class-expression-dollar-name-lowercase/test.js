import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression'],
	description: 'A class expression name that starts with $ is rejected with global_reference_invalid where a reference with that name would be',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'global_reference_invalid' }
});
