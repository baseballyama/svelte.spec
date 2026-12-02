import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.syntax.strings-and-urls"],
	description: "@import with strings, urls and media queries (ported from the reference test css/supports-import)",
	kind: 'compile',
	warnings: []
});
