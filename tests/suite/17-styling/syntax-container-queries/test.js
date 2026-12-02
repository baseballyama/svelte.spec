import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.scope.at-rules"],
	description: "@container preludes (ported from the reference test css/container-query)",
	kind: 'compile',
	warnings: []
});
