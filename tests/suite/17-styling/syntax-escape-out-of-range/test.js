import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "A hexadecimal escape above U+10FFFF in an identifier is accepted and denotes U+FFFD (proposed expected failure: the reference throws a RangeError)",
	kind: 'compile',
	warnings: ['css_unused_selector']
});
