import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'Even unrestricted bindings on input require a static type attribute',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_type' }
});
