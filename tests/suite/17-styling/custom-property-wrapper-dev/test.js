import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.server","css.custom-property.inherit"],
	description: "In dev mode, custom property attributes wrap the component in svelte-css-wrapper with display: contents (ported from the reference test runtime-runes/svelte-meta-css-wrapper; the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, window }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><p>child</p></svelte-css-wrapper> <p>child</p>');
		const wrapper = /** @type {HTMLElement} */ (target.querySelector('svelte-css-wrapper'));
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--color: red', '--size: 2px']);
		const [a, b] = target.querySelectorAll('p');
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 255)');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: red', '--size: 2px']]);
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><p>child</p></svelte-css-wrapper> <p>child</p>');
	}
});
