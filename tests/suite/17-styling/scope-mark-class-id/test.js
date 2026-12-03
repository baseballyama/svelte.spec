import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.mark","css.analysis.class-static","css.analysis.class-dynamic","css.analysis.id"],
	description: "An element with an unknown class value bears the scope; elements whose static class or id cannot match do not (ported from the reference tests css/omit-scoping-attribute-class-static, -class-dynamic and -id)",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },
	props: { unknown: 'whatever' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
				const scoped = (/** @type {Element} */ el) => {
					el.classList.add('probe');
					const result = cs(el).outlineStyle === 'dotted';
					el.classList.remove('probe');
					return result;
				};
		const [dyn, stat, other] = target.querySelectorAll('p');
		const [id, otherId] = target.querySelectorAll('div');
		assert.equal(scoped(dyn), true);
		assert.notEqual(cs(dyn).color, 'rgb(255, 0, 0)');
		dyn.classList.add('foo');
		assert.equal(cs(dyn).color, 'rgb(255, 0, 0)');
		assert.equal(cs(stat).color, 'rgb(255, 0, 0)');
		assert.equal(scoped(other), false);
		assert.equal(cs(id).color, 'rgb(255, 0, 0)');
		assert.equal(scoped(otherId), false);
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const scoped = (/** @type {Element} */ el) => {
				el.classList.add('probe');
				const result = cs(el).outlineStyle === 'dotted';
				el.classList.remove('probe');
				return result;
			};
			const [dyn, stat, other] = root.querySelectorAll('p');
			const [id, otherId] = root.querySelectorAll('div');
			assert.equal(scoped(dyn), true);
			dyn.classList.add('foo');
			assert.equal(cs(dyn).color, 'rgb(255, 0, 0)');
			assert.equal(cs(stat).color, 'rgb(255, 0, 0)');
			assert.equal(scoped(other), false);
			assert.equal(cs(id).color, 'rgb(255, 0, 0)');
			assert.equal(scoped(otherId), false);
		});
	}
});
