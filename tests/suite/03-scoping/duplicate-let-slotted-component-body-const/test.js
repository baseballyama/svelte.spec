import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate'],
	description: 'The same for a component with a slot attribute',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
