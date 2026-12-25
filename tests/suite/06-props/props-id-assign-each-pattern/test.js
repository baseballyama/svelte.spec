import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.constant'],
	description: 'An assignment to the $props.id() binding in a default value of the pattern of an each block is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
