import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: "A leading combinator at the top level is rejected after allowed uses in :has(...) (ported from the reference test validator/css-invalid-combinator-selector-1)",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
