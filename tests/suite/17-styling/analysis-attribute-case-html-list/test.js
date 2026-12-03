import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-case'],
	description: "Values of lang and hreflang are compared case-insensitively and values of role case-sensitively, as the HTML Standard lists them (expected failure: the reference uses another list)",
	kind: 'compile',
	warnings: ['css_unused_selector']
});
