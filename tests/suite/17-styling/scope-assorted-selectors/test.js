import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.analysis.type","css.analysis.descendant","css.scope.specificity"],
	description: "Universal, child, descendant, list, pseudo-element and pseudo-class selectors apply to the elements of the component (ported from the reference tests css/basic, css/universal-selector, css/child-combinator, css/combinator-child, css/descendant-selector-non-top-level-outer, css/nested, css/selector-list and css/pseudo-element)",
	kind: 'runtime',
	props: { dynamic: 'text' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const q = (/** @type {string} */ s) => /** @type {Element} */ (target.querySelector(s));
		assert.equal(cs(q('.inner')).color, 'rgb(0, 0, 255)');
		assert.equal(cs(q('button')).backgroundColor, 'rgb(0, 0, 255)');
		assert.equal(cs(q('p span')).color, 'rgb(255, 0, 0)');
		assert.equal(cs(q('.foo')).fontStyle, 'italic');
		assert.equal(cs(q('.bar')).fontWeight, '700');
		assert.equal(cs(q('em')).textDecoration.includes('underline'), true);
		assert.equal(cs(q('button')).textDecoration.includes('underline'), true);
		assert.notEqual(cs(q('em')).color, 'rgb(0, 128, 0)');
		for (const el of target.querySelectorAll('*')) assert.equal(cs(el).marginLeft, '1px', el.localName);
		assert.notEqual(cs(target).marginLeft, '1px');
	}
});
