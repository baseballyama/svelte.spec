import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() that is part of a larger initializer (an argument of a call) is not the initializer of the declarator and is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
