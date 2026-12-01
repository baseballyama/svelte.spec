import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() in a template expression is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
