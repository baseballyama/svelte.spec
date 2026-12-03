import { defineTest } from '#harness';
import { serverDecls, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.server"],
	description: "Quotes in a custom property value are escaped in the server output and cannot create attributes (ported from the reference test runtime-legacy/css-vars-escape; no client mode: the requirement is about server output, and hydrate mode checks the parsed server output)",
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	props: { attack: '" onload="alert(1)" data-nothing="not important' },

	test({ target, assert }) {
		const wrapper = /** @type {HTMLElement} */ (target.querySelector('svelte-css-wrapper'));
		assert.equal(wrapper.hasAttribute('onload'), false);
		assert.equal(wrapper.hasAttribute('data-nothing'), false);
		assert.equal(wrapper.style.display, 'contents');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: " onload="alert(1)" data-nothing="not important']]);
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><div>hi</div></svelte-css-wrapper>');
	}
});
