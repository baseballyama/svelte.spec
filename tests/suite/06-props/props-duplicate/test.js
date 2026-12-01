import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.duplicate'],
	description: 'Two $props() declarations are rejected',
	kind: 'compile-error',
	error: { code: 'props_duplicate' }
});
