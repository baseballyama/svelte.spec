import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: "A leading combinator inside a top-level @media is rejected (ported from the reference test validator/css-invalid-combinator-selector-3)",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
