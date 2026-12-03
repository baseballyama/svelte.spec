import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.inherit","css.custom-property.server"],
	description: "Custom properties work when components are compiled with hmr (ported from the reference test hydration/css-props-hmr; the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',
	compileOptions: { hmr: true },

	test({ target, assert, window }) {
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><h1>Hello</h1></svelte-css-wrapper>');
		assert.deepEqual(clientDecls(/** @type {Element} */ (target.querySelector('svelte-css-wrapper'))), ['display: contents', '--color: red']);
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('h1'))).color, 'rgb(255, 0, 0)');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: red']]);
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><h1>Hello</h1></svelte-css-wrapper>');
	}
});
