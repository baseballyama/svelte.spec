import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "The column combinator || is not analyzed: the selector is used whenever its subject might match",
	kind: 'compile',
	warnings: []
});
