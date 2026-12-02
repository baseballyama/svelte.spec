import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-case"],
	description: "Values of method and type are compared case-insensitively (ported from the reference test css/attribute-selector-html-case-insensitive)",
	kind: 'compile',
	warnings: []
});
