import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.component'],
	description: 'A transition: directive on a component is component_invalid_directive',
	kind: 'compile-error',
	error: { code: 'component_invalid_directive' }
});
