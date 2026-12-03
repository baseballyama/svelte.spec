import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes", "css.unused.warning"],
	description: "A class selector with a hexadecimal escape that denotes a surrogate (.\\D800) might match an element whose class is U+FFFD, so it is not reported as unused (expected failure: the reference uses the code point itself and reports css_unused_selector)",
	kind: 'compile',
	warnings: []
});
