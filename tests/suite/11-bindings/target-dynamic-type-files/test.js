import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'A dynamic type attribute is rejected with bind:files',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_type' }
});
