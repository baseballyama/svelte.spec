import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() as an operand of the initializer is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
