import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'An identifier that is only referenced (as a global) in the script, without being declared, does not resolve and cannot be bound',
	kind: 'compile-error',
	error: { code: 'bind_invalid_value' }
});
