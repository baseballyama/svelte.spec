import { defineTest } from '#harness';
import { clientDecls, serverDecls } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.dynamic", "css.custom-property.wrapper", "css.custom-property.inherit", "css.custom-property.server"],
	description: "Custom properties of a component and of a svelte:self nested in it are updated independently, and the inner wrapper overrides the inherited value (ported from the reference test runtime-browser/svelte-self-css-custom-properties-dynamic)",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel))).color;
		const [outer, inner] = target.querySelectorAll('svelte-css-wrapper');
		assert.equal(inner.parentElement, outer);
		assert.deepEqual(clientDecls(outer), ['display: contents', '--rail: black']);
		assert.deepEqual(clientDecls(inner), ['display: contents', '--rail: red']);
		assert.equal(color('#s'), 'rgb(0, 0, 0)');
		assert.equal(color('#nested-s'), 'rgb(255, 0, 0)');
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(clientDecls(outer), ['display: contents', '--rail: yellow']);
		assert.deepEqual(clientDecls(inner), ['display: contents', '--rail: lime']);
		assert.equal(color('#s'), 'rgb(255, 255, 0)');
		assert.equal(color('#nested-s'), 'rgb(0, 255, 0)');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--rail: black'], ['display: contents', '--rail: red']]);
	}
});
