import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes", "css.syntax.accept"],
	description: "In an identifier, a hexadecimal escape above U+10FFFF (.\\110000) denotes U+FFFD, so the class selector matches an element whose class is U+FFFD (expected failure: the reference throws a RangeError while compiling)",
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
	}
});
