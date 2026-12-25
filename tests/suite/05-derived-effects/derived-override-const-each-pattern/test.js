import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.const'],
	description: 'An assignment to a constant derived in a function inside an each context pattern',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
