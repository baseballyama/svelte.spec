import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.syntax.nested-rules"],
	description: "A style sheet using comments, at-rules, nested rules, attribute selectors, An+B arguments, namespaces, escapes and percentages is accepted",
	kind: 'compile',
	warnings: []
});
