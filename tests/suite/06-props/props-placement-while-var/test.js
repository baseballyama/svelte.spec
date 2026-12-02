import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement-unbraced'],
	description: 'A var props declaration that is the body of a while statement without a block is accepted (no new scope)',
	kind: 'compile',
	warnings: []
});
