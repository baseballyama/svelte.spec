import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn","css.analysis.html-tag","css.analysis.class-dynamic"],
	description: "Global relative selectors after a scoped one match elements created by {@html ...} inside the scoped element, and nothing outside it (ported from the reference tests css/omit-scoping-attribute-descendant-global-inner, -global-inner-class, -global-inner-multiple and -global-children)",
	kind: 'runtime',
	props: { cls: 'root2' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const q = (/** @type {string} */ s) => /** @type {Element} */ (target.querySelector(s));
		assert.equal(cs(q('.bar')).color, 'rgb(255, 0, 0)');
		assert.equal(cs(q('.bar')).backgroundColor, 'rgb(255, 0, 0)');
		assert.equal(cs(q('em')).fontWeight, '700');
		assert.equal(cs(q('.q')).color, 'rgb(0, 0, 255)');
		assert.notEqual(cs(q('.outside')).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(q('.outside')).color, 'rgb(0, 0, 255)');
	}
});
