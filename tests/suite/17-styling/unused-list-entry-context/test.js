import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.list-entry', 'css.analysis.has'],
	description: 'Each unused entry of a list is reported, also next to a used one; a global entry puts the :has(...) of another entry in a global context',
	kind: 'compile-warning',
	warnings: ['css_unused_selector', 'css_unused_selector']
});
