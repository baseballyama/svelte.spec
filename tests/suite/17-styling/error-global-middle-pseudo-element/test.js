import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.placement"],
	description: ":global(...)::after between local relative selectors is rejected (ported from the reference test validator/css-invalid-global-placement-3)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_placement' }
});
