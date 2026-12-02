import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.strings-and-urls"],
	description: "A double quote inside a single-quoted string (ported from the reference test css/quote-mark-inside-string)",
	kind: 'compile',
	warnings: []
});
