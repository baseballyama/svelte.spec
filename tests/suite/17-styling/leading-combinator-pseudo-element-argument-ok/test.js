import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: 'A complex selector in pseudo-element arguments is not examined, so it may begin with a combinator in a top-level rule',
	kind: 'compile',
});
