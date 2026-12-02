import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.scope.at-rules"],
	description: "@media prelude with media types and keywords (ported from the reference test css/media-query-word)",
	kind: 'compile',
	warnings: []
});
