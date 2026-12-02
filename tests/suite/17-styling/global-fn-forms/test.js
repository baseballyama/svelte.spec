import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn","css.unused.global","css.scope.own-elements"],
	description: "Global selectors apply to the elements of the component and to elements outside it; a :global(...) suffix after a scoped selector matches {@html} content; a plain selector applies to an element nested in another element (ported from the reference tests css/global, css/global-local, css/omit-scoping-attribute and css/omit-scoping-attribute-global)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const q = (/** @type {string} */ s) => /** @type {Element} */ (target.querySelector(s));
		assert.equal(cs(q('.plain')).color, 'rgb(255, 0, 0)');
		assert.equal(cs(q('.foo')).color, 'rgb(255, 192, 203)');
		assert.equal(cs(q('.foo')).fontWeight, '700');
		assert.equal(cs(q('.whatever')).color, 'rgb(0, 128, 0)');
		assert.equal(cs(q('div p')).backgroundColor, 'rgb(255, 0, 0)');
		const outside = document.createElement('div');
		outside.className = 'foo';
		document.body.append(outside);
		assert.equal(cs(outside).color, 'rgb(255, 192, 203)');
		outside.remove();
	}
});
