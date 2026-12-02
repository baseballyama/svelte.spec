import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.unused.warning"],
	description: "A rule with an empty block (only a comment) is accepted and not reported when used (ported from the reference test css/empty-rule)",
	kind: 'compile',
	warnings: []
});
