import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.scope.at-rules"],
	description: "@media preludes with range syntax and functions (ported from the reference test css/media-query)",
	kind: 'compile',
	warnings: []
});
