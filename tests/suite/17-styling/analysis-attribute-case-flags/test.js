import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-case","css.unused.warning"],
	description: "The s flag makes a case-insensitive HTML attribute compare case-sensitively; the i flag does the opposite (ported from the reference test css/attribute-selector-case-sensitive)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
