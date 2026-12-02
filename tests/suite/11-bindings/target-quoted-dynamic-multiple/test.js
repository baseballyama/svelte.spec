import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.select-multiple'],
	description: 'A quoted multiple attribute containing an expression tag is not static text',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_multiple' }
});
