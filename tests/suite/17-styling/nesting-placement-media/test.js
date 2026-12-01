import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: "A nesting selector in a rule inside a top-level at-rule is rejected",
	kind: 'compile-error',
	error: { code: 'css_nesting_selector_invalid_placement' }
});
