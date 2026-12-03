import { defineTest } from '#harness';
import { serverDecls, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.mathml", "css.custom-property.server"],
	description: "In MathML content the wrapper is a svelte-css-wrapper element with display: contents (server only: jsdom MathML elements have no style property, so the client cannot set the custom properties there; the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'ssr',

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--x: 1']]);
		assert.htmlEqual(stripServer(html), '<math><svelte-css-wrapper><mi>x</mi></svelte-css-wrapper></math>');
	}
});
