import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.unused.warning"],
	description: "A rule with an empty block in dev mode (ported from the reference test css/empty-rule-dev)",
	kind: 'compile',
	compileOptions: { dev: true },
	warnings: []
});
