import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant'],
	description: 'An update expression on a let: binding is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
