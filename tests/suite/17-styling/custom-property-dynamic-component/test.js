import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.dynamic-component", "css.custom-property.wrapper", "css.custom-property.server", "css.custom-property.inherit"],
	description: "Custom property attributes on a dynamic component wrap it, and the wrapper and its custom properties are kept when the component changes (the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const wrapper = /** @type {HTMLElement} */ (target.querySelector('svelte-css-wrapper'));
		assert.htmlEqual(stripClient(target), '<button>switch</button><svelte-css-wrapper><p class="a">a</p></svelte-css-wrapper>');
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--color: red']);
		assert.equal(color(/** @type {Element} */ (target.querySelector('.a'))), 'rgb(255, 0, 0)');
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(stripClient(target), '<button>switch</button><svelte-css-wrapper><p class="b">b</p></svelte-css-wrapper>');
		assert.equal(target.querySelector('svelte-css-wrapper'), wrapper);
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--color: red']);
		assert.equal(color(/** @type {Element} */ (target.querySelector('.b'))), 'rgb(255, 0, 0)');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: red']]);
		assert.htmlEqual(stripServer(html), '<button>switch</button><svelte-css-wrapper><p class="a">a</p></svelte-css-wrapper>');
	}
});
