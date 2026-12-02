import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.syntax.nested-rules"],
	description: "@page with page selectors and nested margin at-rules (ported from the reference test css/supports-nested-page)",
	kind: 'compile',
	warnings: []
});
