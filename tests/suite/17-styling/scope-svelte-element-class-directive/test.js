import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark","css.scope.mark-stable","css.analysis.class-directive","css.analysis.class-dynamic"],
	description: "Which svelte:element instances bear the scope depends on their class attribute and class: directives; the scope is kept when the tag and the classes change (ported from the reference test runtime-runes/svelte-element-css-hash)",
	kind: 'runtime',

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
	}
});
