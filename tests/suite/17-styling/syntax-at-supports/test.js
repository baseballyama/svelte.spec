import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.scope.at-rules"],
	description: "@supports (ported from the reference test css/supports-query)",
	kind: 'compile',
	warnings: []
});
