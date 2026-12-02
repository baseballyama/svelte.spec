import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.syntax.strings-and-urls","css.analysis.escapes"],
	description: "Comments around list commas, identifiers beginning with - and --, special characters in strings and an apostrophe in a comment do not change which rules apply (ported from the reference tests css/comments-after-last-selector, css/weird-selectors, css/double-hyphen, css/special-characters, css/comment-with-apostrophe and css/quote-mark-inside-string)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [foo, bar, dash, ddash, bracket] = target.querySelectorAll('div');
		assert.equal(cs(foo).color, 'rgb(255, 0, 0)');
		assert.equal(cs(bar).color, 'rgb(255, 0, 0)');
		assert.equal(cs(dash).color, 'rgb(0, 0, 255)');
		assert.equal(cs(ddash).color, 'rgb(0, 128, 0)');
		assert.equal(cs(bracket).color, 'rgb(0, 0, 255)');
		assert.equal(cs(/** @type {Element} */ (target.querySelector('x'))).color, 'rgb(255, 0, 0)');
		assert.equal(cs(/** @type {Element} */ (target.querySelector('p'))).paddingLeft, '16px');
		assert.equal(cs(/** @type {Element} */ (target.querySelector('.k'))).fontWeight, '700');
	}
});
