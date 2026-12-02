import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.trailing-combinator"],
	description: "A combinator at the end of a selector is rejected (ported from the reference test validator/css-invalid-combinator-selector-4)",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
