import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.mark","css.scope.mark-stable","css.analysis.class-directive","css.analysis.class-dynamic"],
	description: "Which svelte:element instances bear the scope depends on their class attribute and class: directives; the scope is kept when the tag and the classes change (ported from the reference test runtime-runes/svelte-element-css-hash)",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
				const scoped = (/** @type {Element} */ el) => {
					el.classList.add('probe');
					const result = cs(el).outlineStyle === 'dotted';
					el.classList.remove('probe');
					return result;
				};
		const els = () => [...target.querySelectorAll('[data-n]')];
		const expected = [false, true, false, true, true, true];
		const check = () => els().forEach((el, i) => assert.equal(scoped(el), expected[i], String(i + 1)));
		check();
		const [active, tag] = target.querySelectorAll('button');
		active.click();
		flushSync();
		check();
		tag.click();
		flushSync();
		assert.equal(els()[0].localName, 'span');
		check();
		assert.equal(cs(els()[3]).color, 'rgb(255, 0, 0)');
		active.click();
		flushSync();
		check();
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const scoped = (/** @type {Element} */ el) => {
				el.classList.add('probe');
				const result = cs(el).outlineStyle === 'dotted';
				el.classList.remove('probe');
				return result;
			};
			const expected = [false, true, false, true, true, true];
			const els = [...root.querySelectorAll('[data-n]')];
			assert.equal(els.length, 6);
			els.forEach((el, i) => assert.equal(scoped(el), expected[i], String(i + 1)));
			assert.equal(cs(els[1]).color, 'rgb(255, 0, 0)');
		});
	}
});
