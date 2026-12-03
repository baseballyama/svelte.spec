import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.dynamic-component", "css.custom-property.wrapper", "css.custom-property.server"],
	description: "Custom property attributes on svelte:component wrap the rendered component (the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><p class="a">a</p></svelte-css-wrapper>');
		assert.deepEqual(clientDecls(/** @type {Element} */ (target.querySelector('svelte-css-wrapper'))), ['display: contents', '--color: red']);
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('.a'))).color, 'rgb(255, 0, 0)');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: red']]);
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><p class="a">a</p></svelte-css-wrapper>');
	}
});
