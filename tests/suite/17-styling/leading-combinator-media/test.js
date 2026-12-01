import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: "A selector in a top-level at-rule may not begin with a combinator",
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
