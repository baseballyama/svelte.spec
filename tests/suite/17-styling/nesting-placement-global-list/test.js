import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: ":global(&) must be the only complex selector of the list",
	kind: 'compile-error',
	error: { code: 'css_nesting_selector_invalid_placement' }
});
