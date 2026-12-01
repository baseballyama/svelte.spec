import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'A bind: directive and an attribute of the same name on a component element are rejected',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
