import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "@font-face (ported from the reference test css/supports-font-face)",
	kind: 'compile',
	warnings: []
});
