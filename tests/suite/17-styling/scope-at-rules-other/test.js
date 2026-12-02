import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.at-rules","css.scope.at-rules-other","css.syntax.nested-rules"],
	description: "Rules inside @layer and @starting-style are scoped; the order of layers and an unknown at-rule inside a rule are kept (ported from the reference tests css/at-layer, css/at-rule-nested-class and css/unknown-at-rule)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [own, child] = target.querySelectorAll('div');
		assert.equal(cs(own).color, 'rgb(102, 51, 153)');
		assert.equal(cs(own).backgroundColor, 'rgb(255, 0, 0)');
		assert.notEqual(cs(child).color, 'rgb(102, 51, 153)');
		assert.notEqual(cs(child).backgroundColor, 'rgb(255, 0, 0)');
		/** @type {string[]} */
		const selectors = [];
		for (const sheet of document.styleSheets) {
			for (const rule of sheet.cssRules) {
				if (rule.constructor.name === 'CSSStartingStyleRule') {
					for (const inner of /** @type {any} */ (rule).cssRules) selectors.push(inner.selectorText);
				}
			}
		}
		assert.equal(selectors.length, 1);
		assert.equal(own.matches(selectors[0]), true);
		assert.equal(child.matches(selectors[0]), false);
	}
});
