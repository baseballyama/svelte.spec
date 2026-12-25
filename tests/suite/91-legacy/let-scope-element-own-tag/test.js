import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant'],
	description:
		'The binding of a let: directive on an element without a slot attribute is in scope in the start tag of the element',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
