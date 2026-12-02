import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "@charset (ported from the reference test css/supports-charset)",
	kind: 'compile',
	warnings: []
});
