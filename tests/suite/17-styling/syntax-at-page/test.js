import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "@page (ported from the reference test css/supports-page)",
	kind: 'compile',
	warnings: []
});
