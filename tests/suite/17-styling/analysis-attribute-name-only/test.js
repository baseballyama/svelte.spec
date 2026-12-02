import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "An attribute selector without a value matches attributes with and without a value (ported from the reference test css/attribute-selector-only-name)",
	kind: 'compile',
	warnings: []
});
