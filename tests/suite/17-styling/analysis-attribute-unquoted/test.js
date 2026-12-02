import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "An unquoted attribute selector value (ported from the reference test css/attribute-selector-unquoted)",
	kind: 'compile',
	warnings: []
});
