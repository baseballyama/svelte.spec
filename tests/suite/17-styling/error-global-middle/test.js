import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.placement"],
	description: ":global(...) between local relative selectors is rejected (ported from the reference test validator/css-invalid-global-placement)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_placement' }
});
