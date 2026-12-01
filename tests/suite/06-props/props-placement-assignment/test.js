import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() as the right-hand side of an assignment is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
