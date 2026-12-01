import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() as the object of a member expression is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
