import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.at-rules"],
	description: "Rules inside @container (unnamed, named, range syntax) are scoped and analyzed like top-level rules; jsdom does not evaluate container queries, so the effective selectors are read through the CSSOM and tested with Element.matches; the unused .missing rule must match nothing, even the component's own scoped element after it gets the class missing at runtime",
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
		const before = selectors.filter((selector) => own.matches(selector));
		assert.ok(before.length >= 2);
		for (const selector of selectors) assert.equal(child.matches(selector), false, selector);
		// the component's own element, which bears the scope, gets the class `missing` at runtime:
		// the unused .missing rule must still match nothing
		own.classList.add('missing');
		const after = selectors.filter((selector) => own.matches(selector));
		own.classList.remove('missing');
		assert.deepEqual(after, before);
	}
});
