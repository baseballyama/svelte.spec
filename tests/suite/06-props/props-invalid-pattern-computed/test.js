import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.computed'],
	description: 'A computed key in the $props() pattern is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_pattern' }
});
