import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-directives'],
	description: 'An attribute whose name differs only in letter case from that of a later bind: directive decides whether the selector might match',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
