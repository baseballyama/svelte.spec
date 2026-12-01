import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.input-type'],
	description: 'A valueless type attribute is rejected with bind:value',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_type' }
});
