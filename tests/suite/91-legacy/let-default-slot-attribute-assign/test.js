import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant', 'legacy.let.default'],
	description:
		'Assigning a let: binding of the component element in a child with slot="default" is an error, also when the script has a variable of the same name',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
