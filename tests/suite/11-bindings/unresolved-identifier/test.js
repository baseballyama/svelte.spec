import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'Binding to an identifier that does not resolve to a declaration is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_value' }
});
