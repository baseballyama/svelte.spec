import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.nullish","css.custom-property.server","css.custom-property.wrapper"],
	description: "A custom property with the value 0 or false is set; empty, null and undefined values are not (ported from the reference test runtime-runes/component-css-props-falsy; the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',

	test({ target, assert }) {
		const wrapper = /** @type {Element} */ (target.querySelector('svelte-css-wrapper'));
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--zero: 0', '--one: 1', '--f: false']);
		assert.htmlEqual(stripClient(target), '<svelte-css-wrapper><div>Hello</div></svelte-css-wrapper>');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--zero: 0', '--one: 1', '--f: false']]);
		assert.htmlEqual(stripServer(html), '<svelte-css-wrapper><div>Hello</div></svelte-css-wrapper>');
	}
});
