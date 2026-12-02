import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.constant'],
	description: 'A compound assignment to a $props.id() binding inside a function is rejected with constant_assignment',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
