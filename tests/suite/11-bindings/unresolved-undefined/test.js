import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'The global identifier undefined does not resolve to a binding of the component',
	kind: 'compile-error',
	error: { code: 'bind_invalid_value' }
});
