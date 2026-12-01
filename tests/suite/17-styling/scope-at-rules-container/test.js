import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.at-rules"],
	description: "Rules inside @container (unnamed, named, range syntax) are scoped and analyzed like top-level rules; jsdom does not evaluate container queries, so the effective selectors are read through the CSSOM and tested with Element.matches",
	kind: 'runtime',
	warnings: ["css_unused_selector"],

	test({ target, assert, window, document }) {
		const own = target.querySelector('.own');
		const child = target.querySelector('.child');
		/** @type {string[]} */
		const selectors = [];
		for (const sheet of document.styleSheets) {
			for (const rule of sheet.cssRules) {
				if (rule instanceof window.CSSContainerRule) {
					for (const inner of rule.cssRules) selectors.push(/** @type {CSSStyleRule} */ (inner).selectorText);
				}
			}
		}
		assert.equal(selectors.length, 2);
		for (const selector of selectors) {
			assert.equal(own.matches(selector), true, selector);
			assert.equal(child.matches(selector), false, selector);
		}
	}
});
