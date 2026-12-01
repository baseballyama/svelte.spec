import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.nested'],
	description: 'A nested pattern with a default in the $props() pattern is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_pattern' }
});
