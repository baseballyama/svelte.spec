import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression', 'scope.dollar.global-reference'],
	description: 'In a module, a class expression named $$x is rejected with global_reference_invalid, as a $$x reference would be',
	kind: 'compile-error',
	error: { code: 'global_reference_invalid' }
});
