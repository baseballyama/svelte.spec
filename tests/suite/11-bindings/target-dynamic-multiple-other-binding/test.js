import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.select-multiple'],
	description: 'The multiple check applies to every binding except this',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_multiple' }
});
