import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.placement'],
	description: 'A props declaration inside an arrow function body is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
