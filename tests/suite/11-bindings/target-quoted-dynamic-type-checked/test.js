import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'A quoted type attribute containing an expression tag is not static text',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_type' }
});
