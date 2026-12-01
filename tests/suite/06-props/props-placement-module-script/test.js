import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() in the module script is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
