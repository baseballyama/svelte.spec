import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes", "css.syntax.accept"],
	description: "In an identifier, a hexadecimal escape that denotes a surrogate (.\\D800) denotes U+FFFD, so the class selector matches an element whose class is U+FFFD (expected failure: the reference uses the code point itself, reports the selector as unused and removes the rule)",
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
	}
});
