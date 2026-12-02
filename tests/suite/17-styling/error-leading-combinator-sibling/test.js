import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: "A leading + at the top level is rejected (ported from the reference test validator/css-invalid-combinator-selector-2)",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
