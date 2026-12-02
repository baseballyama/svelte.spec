import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark","css.analysis.descendant","css.scope.descendant"],
	description: "Every element that takes part in a match of a descendant selector bears the scope, and the elements in between do not; a child selector that cannot match scopes nothing (ported from the reference tests css/omit-scoping-attribute-whitespace, -whitespace-multiple and -descendant)",
	kind: 'runtime',
	warnings: ['css_unused_selector'],

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
				const scoped = (/** @type {Element} */ el) => {
					el.classList.add('probe');
					const result = cs(el).outlineStyle === 'dotted';
					el.classList.remove('probe');
					return result;
				};
		const q = (/** @type {string} */ s) => /** @type {Element} */ (target.querySelector(s));
		assert.equal(cs(q('.p1')).color, 'rgb(255, 0, 0)');
		assert.equal(scoped(q('.d1')), true);
		assert.equal(scoped(q('.s1')), false);
		assert.equal(cs(q('.p2')).color, 'rgb(255, 0, 0)');
		for (const c of ['.d2', '.s2', '.p2']) assert.equal(scoped(q(c)), true, c);
		for (const c of ['.d3', '.s3', '.p3']) assert.equal(scoped(q(c)), false, c);
		assert.notEqual(cs(q('.p3')).color, 'rgb(255, 0, 0)');
	}
});
