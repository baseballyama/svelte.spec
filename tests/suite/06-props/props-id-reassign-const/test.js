import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.constant'],
	description: 'Assigning to a const binding initialized with $props.id() is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
