import { defineTest } from '#harness';
import { clientDecls } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.dynamic-component", "css.custom-property.inherit"],
	description: "When svelte:component switches to undefined and back, the content is removed and rendered again inside the wrapper, which keeps its custom properties (ported from the reference test runtime-browser/svelte-component-css-custom-properties2)",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel))).color;
		const [b, none, a] = target.querySelectorAll('button');
		const section = /** @type {Element} */ (target.querySelector('section'));
		assert.equal(color('.a'), 'rgb(255, 0, 0)');
		b.click();
		flushSync();
		assert.equal(target.querySelector('.a'), null);
		assert.equal(color('.b'), 'rgb(255, 0, 0)');
		none.click();
		flushSync();
		assert.equal(section.querySelector('p'), null);
		a.click();
		flushSync();
		assert.equal(color('.a'), 'rgb(255, 0, 0)');
		const wrapper = /** @type {Element} */ (section.querySelector('svelte-css-wrapper'));
		assert.equal(wrapper.parentElement, section);
		assert.equal(target.querySelector('.a')?.parentElement, wrapper);
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--color: red']);
	}
});
