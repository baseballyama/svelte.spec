import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.trailing-combinator"],
	description: "A combinator at the end of a selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
