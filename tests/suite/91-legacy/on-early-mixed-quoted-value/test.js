import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.early.value'],
	description: 'An on: directive whose quoted value contains text besides one expression tag is rejected',
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
