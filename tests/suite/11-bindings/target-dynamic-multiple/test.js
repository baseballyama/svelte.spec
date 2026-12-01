import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.select-multiple'],
	description: 'A dynamic multiple attribute on a bound select is rejected',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_multiple' }
});
