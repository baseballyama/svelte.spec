import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: '$props() inside a nested block of the instance script is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
