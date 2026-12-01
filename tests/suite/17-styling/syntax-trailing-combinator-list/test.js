import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.trailing-combinator"],
	description: "A combinator followed by a comma is rejected",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
