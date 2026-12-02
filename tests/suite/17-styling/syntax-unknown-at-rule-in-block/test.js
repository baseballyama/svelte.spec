import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.syntax.nested-rules"],
	description: "An unknown at-rule without a block inside a rule, followed by an empty rule (ported from the reference test css/unknown-at-rule-with-following-rules)",
	kind: 'compile',
	warnings: []
});
