import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.computed'],
	description: 'A computed key is rejected even when it is a string literal',
	kind: 'compile-error',
	error: { code: 'props_invalid_pattern' }
});
