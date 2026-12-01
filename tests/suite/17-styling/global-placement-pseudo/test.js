import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.placement"],
	description: ":global(...) with a pseudo-class in the middle of a complex selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_placement' }
});
