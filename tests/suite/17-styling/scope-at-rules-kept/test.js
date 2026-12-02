import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.at-rules-other"],
	description: "At-rules without rules in their block (@font-face, @page, @property, @counter-style) are kept with their prelude and declarations",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		/** @type {string[]} */
		const found = [];
		for (const sheet of document.styleSheets) {
			for (const rule of sheet.cssRules) found.push(rule.constructor.name + ' ' + rule.cssText.replace(/\s+/g, ' '));
		}
		const has = (/** @type {RegExp} */ re) => assert.ok(found.some((t) => re.test(t)), re + ' in ' + found.join(' | '));
		has(/^CSSFontFaceRule @font-face \{.*font-family: MyFont.*font-weight: bold/);
		has(/^CSSPageRule @page :first \{ margin: 1cm; \}/);
		has(/^CSSPropertyRule @property --size \{/);
		has(/^CSSCounterStyleRule @counter-style thumbs \{/);
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).fontFamily, 'MyFont');
	}
});
