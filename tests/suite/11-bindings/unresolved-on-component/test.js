import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'An unresolved identifier is rejected as the binding expression of a component prop binding',
	kind: 'compile-error',
	error: { code: 'bind_invalid_value' }
});
