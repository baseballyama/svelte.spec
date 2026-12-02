import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.strings-and-urls","css.analysis.attribute"],
	description: "{, } and ; inside strings in selectors and values, and inside comments (ported from the reference test css/special-characters)",
	kind: 'compile',
	warnings: []
});
