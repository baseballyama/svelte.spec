import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'Bindings other than value and this require a static type attribute',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_type' }
});
