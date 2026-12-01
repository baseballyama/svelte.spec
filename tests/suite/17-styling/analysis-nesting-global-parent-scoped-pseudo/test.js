import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting-global-parent"],
	description: "A nested selector whose & is followed by a scoped pseudo-class such as :is(...) is analyzed as usual and can be unused",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
