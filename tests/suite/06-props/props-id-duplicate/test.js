import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.duplicate'],
	description: 'Two $props.id() calls are rejected',
	kind: 'compile-error',
	error: { code: 'props_duplicate' }
});
