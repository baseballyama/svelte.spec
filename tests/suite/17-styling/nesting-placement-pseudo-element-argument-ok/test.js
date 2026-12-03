import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.placement"],
	description: 'A nesting selector in the pseudo-element arguments of a top-level rule is not examined, so it is accepted',
	kind: 'compile',
});
