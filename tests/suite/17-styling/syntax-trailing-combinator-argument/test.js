import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.trailing-combinator"],
	description: 'A combinator followed by the ) that ends pseudo-class arguments is rejected',
	kind: 'compile-error',
	error: { code: 'css_selector_invalid' }
});
