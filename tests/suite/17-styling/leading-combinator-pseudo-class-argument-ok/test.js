import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.selector.leading-combinator"],
	description: 'A complex selector in pseudo-class arguments of a top-level rule may begin with a combinator',
	kind: 'compile',
});
