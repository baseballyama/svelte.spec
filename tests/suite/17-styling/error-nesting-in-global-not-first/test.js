import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: "& at the start of :global(...) at the top level is allowed, elsewhere in it it is not (ported from the reference test compiler-errors/css-nesting-selector-root)",
	kind: 'compile-error',
	error: { code: 'css_nesting_selector_invalid_placement' }
});
