import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: "A nesting selector inside :global(...) must come first",
	kind: 'compile-error',
	error: { code: 'css_nesting_selector_invalid_placement' }
});
