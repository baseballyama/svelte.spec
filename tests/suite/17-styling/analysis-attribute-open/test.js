import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-open"],
	description: "[open] might match every details and dialog element",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
