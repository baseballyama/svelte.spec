import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant'],
	description: 'A binding declared by a let: directive is a constant',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
